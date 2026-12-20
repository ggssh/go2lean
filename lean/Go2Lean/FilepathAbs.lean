import Go2Lean.Os
import Go2Lean.Path

open Std.WP

namespace Go2Lean.Std

/-- [Go unixAbs](https://github.com/golang/go/blob/go1.24.11/src/path/filepath/path.go#L165-L174).
On success join the two strings before cleaning, so an excessive length
still panics even if ".." would shorten the result. Status: exact for a
supplied Unix working directory or error. -/
def absFrom (path wd : GoString) (err : Option Err) : GoM (GoString × Option Err) :=
  match err with
  | some e => pure (default, some e)
  | none =>
    if (Path.joinBytes [wd, path]).length < 2^63 then pure (Path.join [wd, path], none)
    else throw (.panic "strings: Join output length overflow")

theorem absFrom_error (path wd : GoString) (err : Err) :
    absFrom path wd (some err) = pure (default, some err) := rfl

theorem absFrom_ok (path wd : GoString) (h : (Path.joinBytes [wd, path]).length < 2^63) :
    absFrom path wd none = pure (Path.join [wd, path], none) := by
  simp [absFrom, h]

/-- Unix filepath.Abs, without resolving symbolic links. Status: exact
for absolute paths, havoc for the current directory on relative paths. -/
def filepathAbs (path : GoString) : GoIO (GoString × Option Err) := do
  if Path.isAbs path then return (Path.clean path, none)
  let (wd, err) ← osGetwd
  liftM (absFrom path wd err)

theorem filepathAbs_absolute (path : GoString) (w : World) (h : Path.isAbs path = true) :
    (filepathAbs path).run w = .ok ((Path.clean path, none), w) := by
  simp only [filepathAbs, h, ↓reduceIte]
  rfl

theorem filepathAbs_relative (path : GoString) (w : World) (h : Path.isAbs path = false) :
    (filepathAbs path).run w =
      (absFrom path (getwdText w.tick) (ioError w.tick (GoString.ofString "getwd") default)).map
        (fun r => (r, { tick := w.tick + 1 })) := by
  simp only [filepathAbs, h, Bool.false_eq_true, ↓reduceIte]
  change (do let r ← absFrom path (getwdText w.tick) (ioError w.tick (GoString.ofString "getwd") default)
             pure (r, ({ tick := w.tick + 1 } : World)) : GoM _) = _
  cases absFrom path (getwdText w.tick) (ioError w.tick (GoString.ofString "getwd") default) <;> rfl

@[spec] theorem filepathAbs_spec (path : GoString) :
    ⦃ fun _ => True ⦄ filepathAbs path
    ⦃ fun r _ => (Path.isAbs path = true → r = (Path.clean path, none)) ∧
        (r.2 ≠ none → r.1 = default)
      ; fun _ => Path.isAbs path = false ⦄ := by
  vcgen [filepathAbs, osGetwd, World.fresh, absFrom]
  all_goals simp_all

end Go2Lean.Std
