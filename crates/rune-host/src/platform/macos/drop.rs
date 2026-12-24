//! Drags from other apps onto a window, on macOS: file URLs, file promises (screenshot
//! thumbnail, Photos, browsers), bare image data, and plain text. `RuneView` implements
//! `NSDraggingDestination` natively and delegates directly to this per-view handler without any
//! runtime Obj-C subclassing.
//!
//! File drags forward live modifier keys (`[NSEvent modifierFlags]`) and the source's
//! `draggingSourceOperationMask` as [`DragOperations`] through `FileStep::{EnterWith, MoveWith,
//! DropWith}`, and answer AppKit with the `NSDragOperation` matching the runtime's latest
//! [`DropFeedback`] (synced each frame through [`set_feedback`]), so `El::drop_feedback` can
//! choose Copy, Move, or Link with the matching native cursor badge. File promises, bare image
//! data, and ephemeral temporary files are staged copies, so they stay Copy-only.

#![allow(unsafe_code)]

#[doc(hidden)] pub mod staging;

use std::cell::{Cell, RefCell};
use std::collections::hash_map::Entry;
#[cfg(any(test, feature = "test-hooks"))]
use std::path::Path;
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

#[cfg(any(test, feature = "test-hooks"))]
use rune_objc::app_kit::NSPasteboardItem;
use rune_objc::app_kit::{NSPasteboard, NSView};
use rune_objc::foundation::{NSArray, NSDictionary, NSError, NSOperationQueue, NSThread, NSURL};
#[cfg(any(test, feature = "test-hooks"))]
use rune_objc::{Class, Imp, Sel, class, msg_send_super, register_once, sel};
use rune_objc::{
    AnyObject, NSPoint, NSString, RcBlock, Retained, autoreleasepool, lookup_class, msg_send,
};
use rune_core::fx::FxHashMap;
use winit::platform::macos::{MacosDragDestination, WindowExtMacOS};

use crate::el::DropFeedback;
use crate::window::FileStep;
use rune_transfer::drag_out::{DragOperation, DragOperations};

#[doc(hidden)] pub use staging::file_path;
#[cfg(any(test, feature = "test-hooks"))]
use staging::{
    FILE_URL, PLAIN_TEXT, PROMISED_NAME, PROMISED_TYPE, StagedImage, UTF8_TEXT, extension,
    free_name, is_ephemeral_drop_path, url_stem, write_staged_image_with,
};
use staging::{
    Item, PendingDrop, StagedEntry, drop_dir, drop_step, expected_promise_files, has_text_item,
    items, materialize_entries, plain_file_paths, registered_types, spawn_image_drop_with,
    stage_file_item, stage_image, stage_promise_fallback, text_from_pasteboard,
};

#[doc(hidden)] pub struct Dest {
    /// Identifies one window's registration so a late promise from a closed window cannot land in
    /// a later window allocated at the same content view address.
    #[doc(hidden)] pub token: u64,
    #[doc(hidden)] pub steps: Vec<FileStep>,
    /// A drag this view takes is over it.
    #[doc(hidden)] pub over: bool,
    /// Active drag carries plain text only (acceptance follows `set_feedback`).
    over_text: bool,
    /// Latest runtime `DropFeedback` acceptance for an active plain-text drag.
    text_accepted: Option<bool>,
    /// Latest runtime `DropFeedback` for an active file drag (`None` until the first frame
    /// evaluates the hovered target).
    feedback: Option<DropFeedback>,
    /// Active file drag carries promises, image data, or ephemeral temporary files that are
    /// staged as copies, so it is clamped to Copy.
    ephemeral: bool,
    /// The `NSDragOperation` last answered to AppKit for the active drag (`0` refuses).
    last_op: usize,
}

thread_local! {
    /// Each content view's steps since its host last took them, by the view's address (a trusted
    /// internal pointer key, so Fx-hashed).
    #[doc(hidden)] pub static DESTS: RefCell<FxHashMap<usize, Dest>> = RefCell::default();
    static NEXT_TOKEN: Cell<u64> = const { Cell::new(1) };
}

/// Removes a window's content view from `DESTS` when the window goes, so a later window whose
/// view reuses the same address inherits no queued drag steps or hover state.
#[doc(hidden)] pub struct DropTarget {
    #[doc(hidden)] pub key: usize,
    #[doc(hidden)] pub token: u64,
}

impl Drop for DropTarget {
    fn drop(&mut self) {
        DESTS.try_with(|d| {
            // One probe: remove only this registration's entry, not a later window's at the same address.
            if let Entry::Occupied(dest) = d.borrow_mut().entry(self.key) && dest.get().token == self.token { dest.remove(); }
        }).ok();
    }
}

#[doc(hidden)] pub fn register(key: usize) -> DropTarget {
    let token = NEXT_TOKEN.with(|n| {
        let next = n.get();
        n.set(next.wrapping_add(1).max(1));
        next
    });
    DESTS.with(|d| {
        d.borrow_mut().insert(key, Dest {
            token, steps: Vec::new(), over: false, over_text: false, text_accepted: None,
            feedback: None, ephemeral: false, last_op: 0,
        });
    });
    DropTarget { key, token }
}

fn with_dest_mut(key: usize, token: Option<u64>, f: impl FnOnce(&mut Dest)) {
    DESTS.with(|d| {
        let mut map = d.borrow_mut();
        if let Some(dest) = map.get_mut(&key).filter(|dest| token.is_none_or(|t| dest.token == t)) {
            f(dest);
        }
    });
}

struct MacDropDestination {
    #[doc(hidden)] pub key: usize,
}

impl MacosDragDestination for MacDropDestination {
    fn dragging_entered(&self, view: &NSView, info: &AnyObject) -> usize {
        contained(0, || {
            // SAFETY: AppKit invokes `-draggingEntered:` on the main thread with live `NSView` and
            // `NSDraggingInfo`.
            unsafe { update(self.key, view, info) }
        })
    }

    fn dragging_updated(&self, view: &NSView, info: &AnyObject) -> usize {
        contained(0, || {
            // SAFETY: AppKit invokes `-draggingUpdated:` on the main thread with live `NSView` and
            // `NSDraggingInfo`.
            unsafe { update(self.key, view, info) }
        })
    }

    fn dragging_exited(&self, _view: &NSView, _info: Option<&AnyObject>) {
        contained((), || if over(self.key) { push(self.key, FileStep::Leave); });
    }

    fn prepare_for_drag_operation(&self, _view: &NSView, info: &AnyObject) -> bool {
        contained(false, || {
            let (is_over, is_text, text_accepted) = drag_state(self.key);
            if !is_over { return false; }
            if is_text { return text_accepted != Some(false); }
            // SAFETY: AppKit invokes `-prepareForDragOperation:` on the main thread with a live
            // `NSDraggingInfo`.
            let mask: usize = unsafe { msg_send![info, draggingSourceOperationMask] };
            let (feedback, ephemeral) = file_feedback(self.key);
            let allowed = allowed_operations(mask, ephemeral);
            // A file drag whose latest answer or current feedback refuses the drop slides back.
            last_op(self.key) != 0 && ns_operation(mask, chosen_operation(allowed, feedback.as_ref())) != 0
        })
    }

    fn perform_drag_operation(&self, view: &NSView, info: &AnyObject) -> bool {
        contained(false, || {
            // SAFETY: AppKit invokes `-performDragOperation:` on the main thread with live `NSView`
            // and `NSDraggingInfo`.
            unsafe { perform_drop(self.key, view, info) }
        })
    }
}

/// The content view of `window` takes drags of files, file promises and image data. The
/// returned guard removes the view's entry from `DESTS` when the window goes.
#[doc(hidden)] pub fn install(window: &winit::window::Window) -> Option<DropTarget> {
    let view = super::geometry::rune_content_view(window)?;
    let key = Retained::as_ptr(&view) as usize;
    let type_strings: Vec<String> = registered_types().into_iter().map(|s| s.to_string_utf8()).collect();
    let type_refs: Vec<&str> = type_strings.iter().map(String::as_str).collect();
    let handler: Rc<dyn MacosDragDestination> = Rc::new(MacDropDestination { key });
    if !window.set_drag_destination(&type_refs, Some(handler)) {
        return None;
    }
    Some(register(key))
}

/// The steps of drags over `window` since the last call.
#[doc(hidden)] pub fn take(window: &winit::window::Window) -> Vec<FileStep> {
    super::geometry::rune_content_view(window).map_or_else(Vec::new, |v| take_key(Retained::as_ptr(&v) as usize))
}

#[doc(hidden)] pub fn take_key(key: usize) -> Vec<FileStep> {
    DESTS.with(|d| d.borrow_mut().get_mut(&key).map(|d| std::mem::take(&mut d.steps)).unwrap_or_default())
}

/// Syncs the runtime's hovered `DropFeedback` for an active drag on `window`: plain-text drags
/// record acceptance, file drags record the feedback that picks the answered `NSDragOperation`.
#[doc(hidden)] pub fn set_feedback(window: &winit::window::Window, feedback: Option<&DropFeedback>) {
    let (Some(fb), Some(view)) = (feedback, super::geometry::rune_content_view(window)) else { return };
    set_feedback_key(Retained::as_ptr(&view) as usize, fb);
}

#[doc(hidden)] pub fn set_feedback_key(key: usize, fb: &DropFeedback) {
    with_dest_mut(key, None, |dest| {
        if !dest.over { return; }
        if dest.over_text {
            dest.text_accepted = Some(!fb.accepted_operations().is_empty());
        } else if dest.feedback.as_ref() != Some(fb) {
            dest.feedback = Some(fb.clone());
        }
    });
}

fn reset_drag(dest: &mut Dest, over: bool, over_text: bool) {
    (dest.over, dest.over_text, dest.text_accepted) = (over, over_text, None);
    (dest.feedback, dest.ephemeral, dest.last_op) = (None, false, 0);
}

fn push_into(dest: &mut Dest, step: FileStep) {
    // A move replaces the move before it: the host wants only the latest position, modifiers,
    // and allowed operations.
    if matches!(step, FileStep::Move(_) | FileStep::MoveWith { .. })
        && matches!(dest.steps.last(), Some(FileStep::Move(_) | FileStep::MoveWith { .. }))
    {
        dest.steps.pop();
    }
    match step {
        FileStep::Enter(..) | FileStep::EnterWith { .. } | FileStep::EnterFilesAndTextWith { .. } => {
            reset_drag(dest, true, false);
        }
        FileStep::EnterTextWith { .. } => reset_drag(dest, true, true),
        FileStep::Move(_) | FileStep::MoveWith { .. } => dest.over = true,
        FileStep::Drop(..)
        | FileStep::DropWith { .. }
        | FileStep::DropTextWith { .. }
        | FileStep::DropFilesAndTextWith { .. }
        | FileStep::Leave => reset_drag(dest, false, false),
    }
    dest.steps.push(step);
}

#[doc(hidden)] pub fn push(key: usize, step: FileStep) { with_dest_mut(key, None, |dest| push_into(dest, step)); }

#[doc(hidden)] pub fn push_for(key: usize, token: u64, step: FileStep) {
    with_dest_mut(key, Some(token), |dest| push_into(dest, step));
}

#[doc(hidden)] pub fn token(key: usize) -> Option<u64> { DESTS.with(|d| d.borrow().get(&key).map(|d| d.token)) }

#[doc(hidden)] pub fn drag_state(key: usize) -> (bool, bool, Option<bool>) {
    DESTS.with(|d| d.borrow().get(&key).map_or((false, false, None), |d| (d.over, d.over_text, d.text_accepted)))
}

#[doc(hidden)] pub fn over(key: usize) -> bool { drag_state(key).0 }

/// The active file drag's latest runtime feedback and whether it is clamped to Copy.
#[doc(hidden)] pub fn file_feedback(key: usize) -> (Option<DropFeedback>, bool) {
    DESTS.with(|d| d.borrow().get(&key).map_or((None, false), |d| (d.feedback.clone(), d.ephemeral)))
}

#[doc(hidden)] pub fn last_op(key: usize) -> usize { DESTS.with(|d| d.borrow().get(&key).map_or(0, |d| d.last_op)) }

fn set_drag_answer(key: usize, ephemeral: Option<bool>, op: usize) {
    with_dest_mut(key, None, |dest| {
        if let Some(ephemeral) = ephemeral { dest.ephemeral = ephemeral; }
        dest.last_op = op;
    });
}

fn clear_over(key: usize) {
    with_dest_mut(key, None, |dest| reset_drag(dest, false, false));
}

/// `NSDragOperationCopy`.
#[doc(hidden)] pub const NS_COPY: usize = 1;
/// `NSDragOperationLink`.
#[doc(hidden)] pub const NS_LINK: usize = 2;
/// `NSDragOperationGeneric`.
#[doc(hidden)] pub const NS_GENERIC: usize = 4;
/// `NSDragOperationMove`.
#[doc(hidden)] pub const NS_MOVE: usize = 16;

/// The operation a plain-text drag gets: copy, else what the source calls generic, else none (a
/// Rune window's own drag-out offers nothing to the app).
#[doc(hidden)] pub fn operation(mask: usize) -> usize {
    if mask & NS_COPY != 0 { NS_COPY } else if mask & NS_GENERIC != 0 { NS_GENERIC } else { 0 }
}

/// The [`DragOperations`] a source's `draggingSourceOperationMask` allows. `Generic` (what AppKit
/// leaves when ⌘ is held) lets the destination choose, so it allows both Copy and Move. A drag
/// whose items are staged copies (`ephemeral`) is clamped to Copy.
#[doc(hidden)] pub fn allowed_operations(mask: usize, ephemeral: bool) -> DragOperations {
    let mut allowed = DragOperations::NONE;
    if mask & (NS_COPY | NS_GENERIC) != 0 { allowed |= DragOperations::COPY; }
    if mask & (NS_MOVE | NS_GENERIC) != 0 { allowed |= DragOperations::MOVE; }
    if mask & NS_LINK != 0 { allowed |= DragOperations::LINK; }
    if ephemeral { allowed & DragOperations::COPY } else { allowed }
}

/// Live modifier keys from AppKit `NSEventModifierFlags`; ⌘ sets both `cmd` and `logo`.
#[doc(hidden)] pub fn mods_from_flags(flags: usize) -> crate::Mods {
    const SHIFT: usize = 1 << 17;
    const CONTROL: usize = 1 << 18;
    const OPTION: usize = 1 << 19;
    const COMMAND: usize = 1 << 20;
    crate::Mods {
        shift: flags & SHIFT != 0,
        ctrl: flags & CONTROL != 0,
        alt: flags & OPTION != 0,
        cmd: flags & COMMAND != 0,
        logo: flags & COMMAND != 0,
    }
}

/// The modifier keys held right now (`+[NSEvent modifierFlags]`), which AppKit keeps current
/// during a drag session even when the pointer is stationary.
fn current_mods() -> crate::Mods {
    let Some(class) = lookup_class(c"NSEvent") else { return crate::Mods::default() };
    // SAFETY: `+[NSEvent modifierFlags]` is a class method returning `NSEventModifierFlags`
    // (`NSUInteger`), called on the main thread from AppKit drag callbacks.
    let flags: usize = unsafe { msg_send![class, modifierFlags] };
    mods_from_flags(flags)
}

/// The operation a file drag gets from `feedback` within `allowed`. Before the runtime's first
/// feedback arrives it keeps the drag alive as Copy (else Move) so the first frame can evaluate
/// the hovered target; afterwards it follows the feedback, refusing what `allowed` excludes.
#[doc(hidden)] pub fn chosen_operation(allowed: DragOperations, feedback: Option<&DropFeedback>) -> Option<DragOperation> {
    const ORDER: [DragOperation; 3] = [DragOperation::Copy, DragOperation::Move, DragOperation::Link];
    let Some(fb) = feedback else {
        return ORDER[..2].iter().copied().find(|&op| allowed.contains(op));
    };
    match fb.operation() {
        Some(DragOperation::Ask) => {
            let accepted = fb.accepted_operations() & allowed;
            ORDER.into_iter().find(|&op| accepted.contains(op))
        }
        op => op.filter(|&op| allowed.contains(op)),
    }
}

/// The `NSDragOperation` answering AppKit for `op` within the source `mask` (`0` refuses).
#[doc(hidden)] pub fn ns_operation(mask: usize, op: Option<DragOperation>) -> usize {
    let pick = |exact: usize| if mask & exact != 0 { exact } else if mask & NS_GENERIC != 0 { NS_GENERIC } else { 0 };
    match op {
        Some(DragOperation::Copy) => pick(NS_COPY),
        Some(DragOperation::Move) => pick(NS_MOVE),
        Some(DragOperation::Link) => mask & NS_LINK,
        _ => 0,
    }
}

/// Whether a dragged item is materialized as a staged copy rather than handed over in place.
#[doc(hidden)] pub fn is_ephemeral_item(item: &Item) -> bool {
    match item {
        Item::File(path) => staging::is_ephemeral_drop_path(path),
        Item::Promise(_) | Item::Image(..) => true,
    }
}

/// A completed staged drop (promises, image data, ephemeral snapshots) as a Copy-only drop.
#[doc(hidden)] pub fn copy_drop_step(step: FileStep) -> FileStep {
    match step {
        FileStep::Drop(paths, Some(at)) => FileStep::DropWith {
            paths, at, mods: crate::Mods::default(), allowed: DragOperations::COPY, operation: Some(DragOperation::Copy),
        },
        other => other,
    }
}

/// A promise drop's `NSFilePromiseReceiver`s, kept until the drop lands and then released on the
/// main thread rather than on the operation queue's worker.
#[doc(hidden)] pub struct Receivers {
    #[doc(hidden)] pub _held: Vec<Retained<AnyObject>>,
}

// SAFETY: retain counts are atomic, and `Drop` hops onto the main queue whenever `Receivers`
// drops off the main thread so AppKit `NSFilePromiseReceiver`s never deallocate off main.
unsafe impl Send for Receivers {}

impl Drop for Receivers {
    fn drop(&mut self) {
        if !self._held.is_empty() && !NSThread::is_main_thread() {
            struct MainDrop(Vec<Retained<AnyObject>>);
            // SAFETY: moved exclusively onto the main dispatch queue to be dropped on the main thread.
            unsafe impl Send for MainDrop {}
            impl MainDrop { fn release(self) { drop(self.0); } }
            let held = MainDrop(std::mem::take(&mut self._held));
            crate::platform::main_queue::on_main(move || held.release());
        }
    }
}

/// Delivers a completed background drop onto the main dispatch queue, waking winit's run loop so
/// `Host::flush_files` drains it on the next turn, and releases the drop's receivers there.
fn deliver_on_main(key: usize, token: u64, paths: Vec<PathBuf>, at: (f32, f32), keep: &Mutex<Option<Receivers>>) {
    let receivers = keep.lock().unwrap_or_else(|e| e.into_inner()).take();
    let step = copy_drop_step(drop_step(paths, at));
    crate::platform::main_queue::on_main(move || {
        push_for(key, token, step);
        drop(receivers);
    });
}

fn finish_pending(
    key: usize, token: u64, at: (f32, f32), pending: &Mutex<PendingDrop>,
    keep: &Mutex<Option<Receivers>>, step: impl FnOnce(&mut PendingDrop) -> Option<Vec<PathBuf>>,
) {
    let done = step(&mut pending.lock().unwrap_or_else(|e| e.into_inner()));
    if let Some(paths) = done { deliver_on_main(key, token, paths, at, keep); }
}

fn spawn_image_drop(key: usize, token: u64, entries: Vec<StagedEntry>, at: (f32, f32)) -> bool {
    spawn_image_drop_with(entries, at, move |step| {
        let step = copy_drop_step(step);
        crate::platform::main_queue::on_main(move || push_for(key, token, step));
    })
}

/// The drag's position in `view`, in points from its top-left.
unsafe fn location(view: &NSView, info: &AnyObject) -> (f32, f32) {
    // SAFETY: `info` is a live `NSDraggingInfo` from AppKit on the main thread; `-draggingLocation` returns `NSPoint`.
    let p: NSPoint = unsafe { msg_send![info, draggingLocation] };
    let p = view.convert_point_from_view(p, None);
    let y = if view.is_flipped() { p.y } else { view.bounds().size.height - p.y };
    (p.x as f32, y as f32)
}

#[doc(hidden)] pub unsafe fn pasteboard(info: &AnyObject) -> Retained<NSPasteboard> {
    // SAFETY: `info` is a live `NSDraggingInfo` from AppKit on the main thread;
    // `-draggingPasteboard` returns a non-null `+0` `NSPasteboard *`.
    let raw: *mut NSPasteboard = unsafe { msg_send![info, draggingPasteboard] };
    // SAFETY: Retains the returned `NSPasteboard`.
    unsafe { Retained::retain_raw(raw) }.expect("NSDraggingInfo.draggingPasteboard returned null")
}

/// A drag entered or moved: Enter when it starts to be taken, then Move. File drags carry live
/// modifiers and allowed operations and answer with the operation the runtime's feedback chose.
unsafe fn update(key: usize, view: &NSView, info: &AnyObject) -> usize {
    autoreleasepool(|| {
        // SAFETY: called on the main thread from AppKit drag destination callbacks; `view` is a live
        // `NSView`, `info` is a live `NSDraggingInfo`, and the selectors match `NSDraggingInfo`.
        unsafe {
            let mask: usize = msg_send![info, draggingSourceOperationMask];
            let at = location(view, info);
            let (is_over, is_text, text_accepted) = drag_state(key);
            if is_over && is_text {
                let op = operation(mask);
                if op == 0 {
                    push(key, FileStep::Leave);
                    return 0;
                }
                push(key, FileStep::Move(at));
                return if text_accepted == Some(false) { 0 } else { op };
            }
            let mods = current_mods();
            if is_over {
                let (feedback, ephemeral) = file_feedback(key);
                let allowed = allowed_operations(mask, ephemeral);
                if allowed.is_empty() {
                    push(key, FileStep::Leave);
                    return 0;
                }
                push(key, FileStep::MoveWith { at, mods, allowed, operation: None });
                let op = ns_operation(mask, chosen_operation(allowed, feedback.as_ref()));
                set_drag_answer(key, None, op);
                return op;
            }
            let pb = pasteboard(info);
            let found = items(&pb);
            if !found.is_empty() {
                let ephemeral = found.iter().any(|(_, item)| is_ephemeral_item(item));
                let allowed = allowed_operations(mask, ephemeral);
                if allowed.is_empty() { return 0; }
                let paths: Vec<PathBuf> = found.iter().map(|(_, item)| item.hover_path()).collect();
                push(key, FileStep::EnterWith { paths, at, mods, allowed, operation: None });
                let op = ns_operation(mask, chosen_operation(allowed, None));
                set_drag_answer(key, Some(ephemeral), op);
                return op;
            }
            let op = operation(mask);
            if op != 0 && has_text_item(&pb) {
                push(key, FileStep::EnterTextWith {
                    at, mods: crate::Mods::default(), allowed: DragOperations::COPY, operation: None,
                });
                return op;
            }
            0
        }
    })
}

/// Runs an AppKit drag callback's body. A panic answers `refused` instead of unwinding into
/// AppKit, which would abort the app.
#[doc(hidden)] pub fn contained<T>(refused: T, body: impl FnOnce() -> T) -> T {
    contained_named("drop callback", refused, body)
}

fn contained_named<T>(what: &str, refused: T, body: impl FnOnce() -> T) -> T {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)).unwrap_or_else(|_| {
        eprintln!("rune: {what} panicked");
        refused
    })
}

#[doc(hidden)] pub fn make_promise_reader(
    key: usize, token: u64, at: (f32, f32), pending_files: Arc<Mutex<PendingDrop>>,
    keep_files: Arc<Mutex<Option<Receivers>>>,
    extract: impl Fn(*mut NSURL, *mut NSError) -> Option<PathBuf> + 'static,
) -> RcBlock<dyn Fn(*mut NSURL, *mut NSError)> {
    let extract: Box<dyn Fn(*mut NSURL, *mut NSError) -> Option<PathBuf>> = Box::new(extract);
    RcBlock::new(move |url: *mut NSURL, error: *mut NSError| {
        contained_named("file promise reader", (), || {
            let path = extract(url, error);
            finish_pending(key, token, at, &pending_files, &keep_files, |p| p.finish_promise(path));
        });
    })
}

/// The drop: files at once, image data copied synchronously from the live pasteboard and written
/// off the UI thread, and file promises once their sources have written them, all in one
/// `FileStep::Drop`.
unsafe fn perform_drop(key: usize, view: &NSView, info: &AnyObject) -> bool {
    autoreleasepool(|| {
        // SAFETY: AppKit invokes `-performDragOperation:` on the main thread with a live
        // `NSView` and a live `NSDraggingInfo`.
        unsafe {
            let (at, pb) = (location(view, info), pasteboard(info));
            let mask: usize = msg_send![info, draggingSourceOperationMask];
            let items = items(&pb);
            let mut entries = Vec::with_capacity(items.len());
            let mut produced = Vec::with_capacity(items.len());
            let (mut has_staged, mut promised) = (false, false);
            for (item, found) in &items {
                let entry = match found {
                    Item::File(path) => stage_file_item(item, path),
                    Item::Image(kind, ext) => stage_image(item, kind, ext).map(StagedEntry::Image),
                    Item::Promise(_) => {
                        promised = true;
                        None
                    }
                };
                produced.push(entry.is_some());
                if let Some(entry) = entry {
                    has_staged |= entry.needs_background_write();
                    entries.push(entry);
                }
            }
            if promised && let Some(tok) = token(key) {
                match receive(key, tok, &pb, entries, has_staged, at) {
                    Ok(()) => { clear_over(key); return true; }
                    Err(returned) => {
                        let mut kept = returned.into_iter();
                        let mut rebuilt = Vec::with_capacity(items.len());
                        has_staged = false;
                        for ((item, found), had_entry) in items.iter().zip(produced) {
                            let entry = if had_entry {
                                kept.next()
                            } else if matches!(found, Item::Promise(_)) {
                                stage_promise_fallback(item)
                            } else {
                                None
                            };
                            if let Some(entry) = entry {
                                has_staged |= entry.needs_background_write();
                                rebuilt.push(entry);
                            }
                        }
                        entries = rebuilt;
                    }
                }
            }
            if has_staged {
                let fallback_files = plain_file_paths(&entries);
                if let Some(tok) = token(key) && spawn_image_drop(key, tok, entries, at) {
                    clear_over(key);
                    return true;
                }
                if !fallback_files.is_empty() {
                    push(key, copy_drop_step(FileStep::Drop(fallback_files, Some(at))));
                    return true;
                }
                push(key, FileStep::Leave);
                return false;
            }
            let paths = plain_file_paths(&entries);
            if paths.is_empty() {
                if drag_state(key).2 != Some(false) && let Some(text) = text_from_pasteboard(&pb) {
                    push(key, FileStep::DropTextWith {
                        text, at, mods: crate::Mods::default(),
                        allowed: DragOperations::COPY, operation: Some(DragOperation::Copy),
                    });
                    return true;
                }
                push(key, FileStep::Leave);
                return false;
            }
            // Real files: deliver the operation matching the cursor badge AppKit showed.
            let (feedback, ephemeral) = file_feedback(key);
            let allowed = allowed_operations(mask, ephemeral);
            let chosen = chosen_operation(allowed, feedback.as_ref());
            if ns_operation(mask, chosen) == 0 {
                push(key, FileStep::Leave);
                return false;
            }
            push(key, FileStep::DropWith { paths, at, mods: current_mods(), allowed, operation: chosen });
            true
        }
    })
}

/// Asks each promise's source to write its files into a temporary folder and, when staged images
/// are also present, offloads their transcoding and disk writes onto a background thread. Once
/// every asynchronous task finishes, all paths drop together at `at`.
#[doc(hidden)] pub unsafe fn receive(
    key: usize, token: u64, pb: &NSPasteboard, entries: Vec<StagedEntry>, has_staged: bool, at: (f32, f32),
) -> Result<(), Vec<StagedEntry>> {
    // SAFETY: called on the main thread with a live `NSPasteboard`; Objective-C selectors match
    // `NSPasteboard`/`NSFilePromiseReceiver`/`NSOperationQueue`, `keep` retains every receiver
    // until the drop lands (where AppKit passes a live `NSURL` when `error` is null), and
    // `deliver_on_main` hops back to the main queue before touching thread-local state.
    unsafe {
        let Some(class) = lookup_class(c"NSFilePromiseReceiver") else { return Err(entries) };
        let classes = NSArray::from_ptrs(&[std::ptr::from_ref(class).cast::<AnyObject>()]);
        let opts = NSDictionary::new();
        let raw_receivers: *mut NSArray = msg_send![pb, readObjectsForClasses: classes.as_ptr(), options: opts.as_ptr()];
        let Some(receivers) = Retained::retain_raw(raw_receivers) else { return Err(entries) };
        let receivers = receivers.to_vec();
        if receivers.is_empty() { return Err(entries); }
        let Some(dir) = drop_dir() else { return Err(entries) };
        // The sources write off the main thread; staged images run on their own worker; the drop
        // is queued back on the main queue once every piece has finished, and not before every
        // receiver has been asked (a fast source can answer while the next is still being asked).
        let queue = NSOperationQueue::new();
        let leading = if has_staged { Vec::new() } else { plain_file_paths(&entries) };
        let pending = Arc::new(Mutex::new(PendingDrop::registering(leading)));
        pending.lock().unwrap_or_else(|e| e.into_inner()).add_expected(usize::from(has_staged));
        // The receivers live until the drop lands, and go on the main thread.
        let keep = Arc::new(Mutex::new(Some(Receivers { _held: receivers.clone() })));
        let destination = NSURL::file_url_with_path_is_directory(&NSString::from_str(&dir.to_string_lossy()), true);
        for receiver in &receivers {
            let reader = make_promise_reader(key, token, at, pending.clone(), keep.clone(), |url, error| {
                error
                    .is_null()
                    .then(|| url.as_ref()?.path())
                    .flatten()
                    .map(|p| PathBuf::from(p.to_string_utf8()))
            });
            let _: () = msg_send![receiver, receivePromisedFilesAtDestination: destination.as_ptr(), options: opts.as_ptr(),
                operationQueue: queue.as_ptr(), reader: reader.as_ptr()];
            // `fileNames` is populated once `receivePromisedFilesAtDestination:` is called and
            // matches the actual promised files even when `fileTypes` advertises multiple UTIs.
            let types_raw: *mut NSArray = msg_send![receiver, fileTypes];
            let names_raw: *mut NSArray = msg_send![receiver, fileNames];
            let types_count = Retained::retain_raw(types_raw).map_or(0, |t| t.count());
            let names_count = Retained::retain_raw(names_raw).map_or(0, |n| n.count());
            let files = expected_promise_files(names_count, types_count);
            pending.lock().unwrap_or_else(|e| e.into_inner()).add_expected(files);
        }
        if has_staged {
            let fallback_files = plain_file_paths(&entries);
            let (pending_imgs, keep_imgs) = (pending.clone(), keep.clone());
            let spawned = std::thread::Builder::new().name("rune-drop-write".into()).spawn(move || {
                let leading = materialize_entries(entries);
                finish_pending(key, token, at, &pending_imgs, &keep_imgs, |p| p.finish_leading(leading));
            });
            if spawned.is_err() {
                finish_pending(key, token, at, &pending, &keep, |p| p.finish_leading(fallback_files));
            }
        }
        finish_pending(key, token, at, &pending, &keep, PendingDrop::finish_registering);
        Ok(())
    }
}
