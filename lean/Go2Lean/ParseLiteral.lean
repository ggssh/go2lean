/- Reduce strconv integer conversions on Go literals in go_norm. -/
import Go2Lean.Errors

namespace Go2Lean.Strconv

open Lean in
private def intLiteral (e : Expr) : Bool :=
  let_expr OfNat.ofNat _ n _ := e | false
  n.rawNatLit?.isSome

open Lean Meta Simp in
/-- Reduce the actual parser, retaining its error and replacing the numeric
result by a literal. Kernel reduction keeps this independent of the host Go
and Lean runtimes. Go source literals translate to ofList or default. -/
private def reduceParseLit (e s : Expr) (signed : Bool) : SimpM DStep := do
  if e.hasFVar || e.hasMVar then return .continue
  unless s.isAppOf ``Inhabited.default do
    let_expr GoString.ofList bs _ := s | return .continue
    -- Bound kernel work even on long constants. 128 covers all 64 binary
    -- digits separated by underscores, plus a sign.
    let some (_, xs) := bs.listLit? | return .continue
    if xs.length > 128 then return .continue
    for x in xs do
      if (← getUInt8Value? x).isNone then return .continue
  let env ← getEnv
  let .ok pair := Kernel.whnf env {} e | return .continue
  let_expr Prod.mk a b v err := pair | return .continue
  -- Read all 64 bits, including the sign bit. Int64.ofNat recovers the
  -- signed interpretation of the same bits even at MinInt64.
  let bits := if signed then mkApp (mkConst ``Int64.toUInt64) v else v
  let .ok (.lit (.natVal n)) := Kernel.whnf env {} (mkApp (mkConst ``UInt64.toNat) bits)
    | return .continue
  let value := if signed then toExpr (Int64.ofNat n) else toExpr (UInt64.ofNat n)
  return .visit (mkApp4 pair.getAppFn a b value err)

open Lean in
dsimproc ↓ [go_simp] reduceAtoi (atoi _) := fun e => do
  let_expr atoi s := e | return .continue
  reduceParseLit e s true

open Lean in
dsimproc ↓ [go_simp] reduceParseInt (parseInt _ _ _) := fun e => do
  let_expr parseInt s base bits := e | return .continue
  unless intLiteral base && intLiteral bits do return .continue
  reduceParseLit e s true

open Lean in
dsimproc ↓ [go_simp] reduceParseUint (parseUint _ _ _) := fun e => do
  let_expr parseUint s base bits := e | return .continue
  unless intLiteral base && intLiteral bits do return .continue
  reduceParseLit e s false

-- Expose the fields to errors.As without evaluating the quoted diagnostic.
attribute [go_simp] numError

/-- On any failing Atoi call, errors.As recovers the function name and
the unmodified input, including a sign if present. -/
theorem atoi_as (s : GoString) (ne : NumError)
    (h : errorsAsF NumError true (atoi s).2 = some ne) :
    ne.Func = GoString.ofString "Atoi" ∧ ne.Num = s := by
  simp only [atoi, parseIntWith] at h
  split at h
  · simp only [numError, NumError.toErr_eq, errorsAsF_toErrPtr, Option.some.injEq] at h
    exact h ▸ ⟨rfl, rfl⟩
  split at h
  all_goals try simp only [signedResult] at h
  all_goals repeat' split at h
  all_goals simp only [numError, NumError.toErr_eq, errorsAsF_toErrPtr, errorsAsF_none,
    Option.some.injEq, reduceCtorEq] at h
  all_goals exact h ▸ ⟨rfl, rfl⟩

end Go2Lean.Strconv
