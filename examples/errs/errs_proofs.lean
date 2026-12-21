/-
Proofs of the contracts in Errs.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.errs.errs_gen

open Go2Lean Std.WP

namespace examples.errs

theorem KeyError.Error.correct : KeyError.Error.spec := by
  intro e
  go_verify [KeyError.Error]
go_spec KeyError.Error.correct

theorem KeyError.Unwrap.correct : KeyError.Unwrap.spec := by
  intro e
  go_verify [KeyError.Unwrap]
go_spec KeyError.Unwrap.correct

theorem Find.correct : Find.spec := by
  intro key
  vcgen [Find]
  all_goals go_norm
  all_goals simp_all
  all_goals decide
go_spec Find.correct

theorem Lookup.correct : Lookup.spec := by
  intro key code
  vcgen [Lookup]
  all_goals go_norm
  -- The KeyError wraps the error of Find: errors.Is looks through it.
  all_goals simp_all [KeyError.Unwrap]
  all_goals (try decide)
  all_goals grind
go_spec Lookup.correct

theorem IsNotFound.correct : IsNotFound.spec := by
  intro err
  go_verify [IsNotFound]
go_spec IsNotFound.correct

theorem IsNil.correct : IsNil.spec := by
  intro err
  go_verify [IsNil]
go_spec IsNil.correct

theorem CodeOf.correct : CodeOf.spec := by
  intro err
  go_verify [CodeOf]
go_spec CodeOf.correct

theorem LookupCode.correct : LookupCode.spec := by
  intro key code
  go_verify [LookupCode]
go_spec LookupCode.correct

theorem HasKeyError.correct : HasKeyError.spec := by
  intro key code
  go_verify [HasKeyError]
go_spec HasKeyError.correct

theorem AsInReturn.correct : AsInReturn.spec := by
  intro code
  go_verify [AsInReturn]
go_spec AsInReturn.correct

theorem Both.correct : Both.spec := by
  intro a b
  go_verify [Both]
go_spec Both.correct

theorem Joined.correct : Joined.spec := by
  intro a b
  go_verify [Joined]
go_spec Joined.correct

theorem UnwrapOnce.correct : UnwrapOnce.spec := by
  intro key
  go_verify [UnwrapOnce]
go_spec UnwrapOnce.correct

theorem UnwrapJoin.correct : UnwrapJoin.spec := by
  go_verify [UnwrapJoin]
go_spec UnwrapJoin.correct

theorem NewIsNotSentinel.correct : NewIsNotSentinel.spec := by
  go_verify [NewIsNotSentinel]
go_spec NewIsNotSentinel.correct

theorem PlainErrorf.correct : PlainErrorf.spec := by
  go_verify [PlainErrorf]
go_spec PlainErrorf.correct

theorem IsSyntax.correct : IsSyntax.spec := by
  intro s
  go_verify [IsSyntax]
go_spec IsSyntax.correct

theorem IsRange.correct : IsRange.spec := by
  intro s
  go_verify [IsRange]
go_spec IsRange.correct

theorem Text.correct : Text.spec := by
  intro err
  go_verify [Text]
go_spec Text.correct

theorem KeyText.correct : KeyText.spec := by
  intro key code
  go_verify [KeyText]
go_spec KeyText.correct

theorem CodeError.Error.correct : CodeError.Error.spec := by
  intro e
  go_verify [CodeError.Error]
go_spec CodeError.Error.correct

theorem FirstCode.correct : FirstCode.spec := by
  intro a b
  go_verify [FirstCode]
go_spec FirstCode.correct

theorem SecondCode.correct : SecondCode.spec := by
  intro a
  go_verify [SecondCode]
go_spec SecondCode.correct

theorem JoinText.correct : JoinText.spec := by
  intro a b
  go_verify [JoinText]
go_spec JoinText.correct

theorem MakeCodeError.correct : MakeCodeError.spec := by
  intro code msg
  go_verify [MakeCodeError]
go_spec MakeCodeError.correct

theorem NestedCode.correct : NestedCode.spec := by
  intro code
  vcgen [NestedCode]
  all_goals go_norm
  -- errors.As looks through the Unwrap method of the KeyError.
  all_goals simp_all [KeyError.Unwrap]
go_spec NestedCode.correct

theorem PtrError.Error.correct : PtrError.Error.spec := by
  intro e
  go_verify [PtrError.Error]
go_spec PtrError.Error.correct

theorem PtrError.Unwrap.correct : PtrError.Unwrap.spec := by
  intro e
  go_verify [PtrError.Unwrap]
go_spec PtrError.Unwrap.correct

theorem NewPtrError.correct : NewPtrError.spec := by
  intro code msg
  go_verify [NewPtrError]
go_spec NewPtrError.correct

theorem PtrCode.correct : PtrCode.spec := by
  intro err
  vcgen [PtrCode]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap, PtrError.Unwrap]
  all_goals grind
go_spec PtrCode.correct

theorem PtrWrapped.correct : PtrWrapped.spec := by
  intro code
  vcgen [PtrWrapped]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap, PtrError.Unwrap]
  all_goals grind
go_spec PtrWrapped.correct

theorem PtrNested.correct : PtrNested.spec := by
  intro code
  vcgen [PtrNested]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap, PtrError.Unwrap]
  all_goals grind
go_spec PtrNested.correct

theorem PtrOuter.correct : PtrOuter.spec := by
  intro code
  vcgen [PtrOuter]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap, PtrError.Unwrap]
  all_goals grind
go_spec PtrOuter.correct

theorem PtrWrapsSentinel.correct : PtrWrapsSentinel.spec := by
  intro msg
  vcgen [PtrWrapsSentinel]
  all_goals go_norm
  all_goals simp_all [PtrError.Unwrap, Ptr.get]
go_spec PtrWrapsSentinel.correct

theorem PtrIsNotValue.correct : PtrIsNotValue.spec := by
  intro code
  vcgen [PtrIsNotValue]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap]
go_spec PtrIsNotValue.correct

theorem ValueIsNotPtr.correct : ValueIsNotPtr.spec := by
  intro code
  vcgen [ValueIsNotPtr]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap]
go_spec ValueIsNotPtr.correct

theorem PtrKeyCode.correct : PtrKeyCode.spec := by
  intro code
  go_verify [PtrKeyCode]
go_spec PtrKeyCode.correct

theorem PtrText.correct : PtrText.spec := by
  intro msg
  vcgen [PtrText]
  all_goals go_norm
  all_goals simp_all [PtrError.Error, Ptr.get]
go_spec PtrText.correct

theorem PtrErrorf.correct : PtrErrorf.spec := by
  intro msg
  vcgen [PtrErrorf]
  all_goals go_norm
  all_goals simp_all [PtrError.Error, Ptr.get]
go_spec PtrErrorf.correct

theorem PtrJoined.correct : PtrJoined.spec := by
  intro code
  vcgen [PtrJoined]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap, PtrError.Unwrap]
  all_goals grind
go_spec PtrJoined.correct

theorem IsEOF.correct : IsEOF.spec := by
  intro err
  go_verify [IsEOF]
go_spec IsEOF.correct

theorem IsEOFExact.correct : IsEOFExact.spec := by
  intro err
  go_verify [IsEOFExact]
go_spec IsEOFExact.correct

theorem EOFWrapped.correct : EOFWrapped.spec := by
  intro s
  go_verify [EOFWrapped]
go_spec EOFWrapped.correct

theorem ReadErr.correct : ReadErr.spec := by
  intro n
  go_verify [ReadErr]
go_spec ReadErr.correct

theorem IsMissing.correct : IsMissing.spec := by
  intro err
  go_verify [IsMissing]
go_spec IsMissing.correct

theorem MissingWrapped.correct : MissingWrapped.spec := by
  intro name
  go_verify [MissingWrapped]
go_spec MissingWrapped.correct

theorem NumErrFunc.correct : NumErrFunc.spec := by
  intro s
  have hfn : GoString.ofString "Atoi" = GoString.ofList [65, 116, 111, 105] := by decide +kernel
  vcgen [NumErrFunc]
  all_goals go_norm
  all_goals simp_all
  case vc2 =>
    right
    refine Eq.trans (Strconv.atoi_as s _ ?_).1 hfn
    grind
  all_goals grind
go_spec NumErrFunc.correct

theorem NumErrNum.correct : NumErrNum.spec := by
  intro s
  vcgen [NumErrNum]
  all_goals go_norm
  all_goals simp_all
  case vc2 =>
    right
    refine (Strconv.atoi_as s _ ?_).2
    grind
  all_goals grind
go_spec NumErrNum.correct

theorem NumErrIsSyntax.correct : NumErrIsSyntax.spec := by
  intro s
  vcgen [NumErrIsSyntax]
  all_goals go_norm
  all_goals simp_all
  all_goals grind
go_spec NumErrIsSyntax.correct

theorem NumErrNone.correct : NumErrNone.spec := by
  go_verify [NumErrNone]
go_spec NumErrNone.correct

theorem NumErrWrapped.correct : NumErrWrapped.spec := by
  intro s
  vcgen [NumErrWrapped]
  all_goals go_norm
  all_goals simp_all [KeyError.Unwrap, PtrError.Unwrap]
  all_goals grind
go_spec NumErrWrapped.correct

/-- `uint(n) % 14` of the switch is `n % 14` for an `n` that is not negative. -/
theorem Build.mod (n : Int64) (h : 0 ≤ n.toInt) :
    ((conv n : UInt64) % 14).toNat = n.toInt % 14 := by
  rw [UInt64.toNat_mod, conv_int64_uint64]
  have := Int64.toInt_lt n
  have h14 : (14 : UInt64).toNat = 14 := rfl
  rw [h14]
  omega

set_option maxHeartbeats 1000000 in
theorem Build.correct : Build.spec := by
  intro n s
  have hmod := Build.mod n
  vcgen [Build]
  all_goals (try go_nodeep go_fn_inst)
  -- The case of the switch that n selects: m is `uint(n) % 14`.
  all_goals (generalize (conv n : UInt64) % 14 = m at *)
  all_goals (try (subst_vars; simp at hmod; go_norm; go_tmod; omega))
  go_vcs
go_spec Build.correct

theorem SentinelBits.correct : SentinelBits.spec := by
  intro err
  apply Std.triple_of
  intro _
  obtain ⟨kind, h⟩ : (SentinelBits err).Returns := by
    simp [SentinelBits, Std.errorsIs]
    repeat' first | exact ⟨_, rfl⟩ | split
  refine ⟨kind, h, ?_⟩
  simp only [Err.isSentinel_iff, forall_exists_index]
  repeat' apply And.intro
  all_goals
    intros
    subst err
    simp [SentinelBits, Std.errorsIs, Io.eof, Io.errUnexpectedEOF,
      Fs.errExist, Fs.errNotExist] at h
    cases h
    rfl
go_spec SentinelBits.correct

theorem TypeBits.correct : TypeBits.spec := by
  intro err
  go_verify [TypeBits]
go_spec TypeBits.correct

theorem ValueBits.correct : ValueBits.spec := by
  intro err
  go_verify [ValueBits]
go_spec ValueBits.correct

theorem Classify.correct : Classify.spec := by
  intro n s
  go_verify [Classify]
go_spec Classify.correct

end examples.errs
