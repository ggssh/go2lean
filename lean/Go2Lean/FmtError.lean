/-
Plain fmt.Sprintf verbs for errors (#640). Dispatch requires a nil interface
or an ordinary non-nil error whose Error method returns its modeled text
without side effects. In particular a fmt.Formatter can change both the
bytes and the program state (#642). Keep these helpers separate from
fmtErrArg, which does not establish that restriction.
[Go 1.24.11 fmt/print.go](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L621-L720)
-/
import Go2Lean.Errors

open Std.WP

namespace Go2Lean

/-- The unmodified %v verb prints a nil interface as "<nil>". -/
def Fmt.errorV (e : Option Err) : GoString :=
  match e with
  | none => .ofList [60, 110, 105, 108, 62]
  | some x => x.text

@[go_simp] theorem Fmt.errorV_none :
    errorV none = GoString.ofList [60, 110, 105, 108, 62] := rfl

@[go_simp] theorem Fmt.errorV_toErrPtr {α : Type} [ErrType α] (x : α) :
    errorV (toErrPtr x) = ErrType.error x := by
  simp [errorV, toErrPtr, Err.text]

@[go_simp] theorem Fmt.errorV_toErr {α : Type} [ErrType α] (x : α) :
    errorV (toErr x) = ErrType.error x := by
  simp [errorV, toErr, Err.text]

/-- Bytes for literal text interspersed with %q on a string and %v on
an ordinary error. Quote the original bytes, including invalid UTF-8. -/
def Fmt.quotedErrorBytes (pre key sep : GoString) (e : Option Err) (post : GoString) :
    List UInt8 :=
  pre.data.toList ++ Strconv.quote key.data 34 false false ++ sep.data.toList ++
    (errorV e).data.toList ++ post.data.toList

namespace Std

/-- Exact for fmt.Sprintf("%v", err) in the domain above. -/
def fmtSprintfError (e : Option Err) : GoM GoString := pure (Fmt.errorV e)

@[spec] theorem fmtSprintfError_spec (e : Option Err) :
    ⦃ True ⦄ fmtSprintfError e ⦃ fun s => s = Fmt.errorV e ⦄ := by
  vcgen [fmtSprintfError]

/-- Exact for fmt.Sprintf(pre+"%q"+sep+"%v"+post, key, err) with literal
pre, sep and post containing no percent signs and representable output. -/
def fmtSprintfQuotedError (pre key sep : GoString) (e : Option Err) (post : GoString) :
    GoM GoString :=
  let bs := Fmt.quotedErrorBytes pre key sep e post
  if h : bs.length < 2^63 then pure (.ofList bs h)
  else throw (.panic "fmt: text too long")

@[spec] theorem fmtSprintfQuotedError_spec (pre key sep : GoString) (e : Option Err)
    (post : GoString) :
    ⦃ (Fmt.quotedErrorBytes pre key sep e post).length < 2^63 ⦄
    fmtSprintfQuotedError pre key sep e post
    ⦃ fun s => s.data.toList = pre.data.toList ++ Strconv.quote key.data 34 false false ++
      sep.data.toList ++ (Fmt.errorV e).data.toList ++ post.data.toList ⦄ := by
  vcgen [fmtSprintfQuotedError]
  all_goals simp_all [GoString.ofList, Fmt.quotedErrorBytes]

end Std
end Go2Lean
