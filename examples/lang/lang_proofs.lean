/-
Proofs of the contracts in Lang.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.lang.lang_gen

open Go2Lean Std.WP

namespace examples.lang

theorem CodeErr.Error.correct : CodeErr.Error.spec := by
  intro e
  go_verify [CodeErr.Error]
go_spec CodeErr.Error.correct

theorem Buffer.correct : Buffer.spec := by
  intro n c
  go_verify [Buffer]
go_spec Buffer.correct

theorem BufferAny.correct : BufferAny.spec := by
  intro n c
  vcgen [BufferAny, Slice.makeCap, Slice.make]
  all_goals (simp only [Array.size_replicate, conv_int8_int64] at *; apply Int.toNat_of_nonneg; omega)
go_spec BufferAny.correct

theorem WithSeven.correct : WithSeven.spec := by
  intro n
  go_verify [WithSeven]
go_spec WithSeven.correct

theorem Color.Name.correct : Color.Name.spec := by
  intro c
  go_verify [Color.Name]
go_spec Color.Name.correct

theorem Color.Next.correct : Color.Next.spec := by
  intro c
  go_verify [Color.Next]
go_spec Color.Next.correct

theorem Cycle.correct : Cycle.spec := by
  intro n
  go_verify [Cycle]
go_spec Cycle.correct

theorem FromInt.correct : FromInt.spec := by
  intro i
  go_verify [FromInt]
go_spec FromInt.correct

theorem ToInt.correct : ToInt.spec := by
  intro c
  go_verify [ToInt]
go_spec ToInt.correct

theorem Path.IsAbs.correct : Path.IsAbs.spec := by
  intro p
  go_verify [Path.IsAbs]
go_spec Path.IsAbs.correct

theorem Path.Join.correct : Path.Join.spec := by
  intro p q
  go_verify [Path.Join]
go_spec Path.Join.correct

theorem Path.Str.correct : Path.Str.spec := by
  intro p
  go_verify [Path.Str]
go_spec Path.Str.correct

theorem Stack.Push.correct : Stack.Push.spec := by
  intro s x
  go_verify [Stack.Push]
go_spec Stack.Push.correct

theorem Stack.Len.correct : Stack.Len.spec := by
  intro s
  go_verify [Stack.Len]
go_spec Stack.Len.correct

theorem Stack.Top.correct : Stack.Top.spec := by
  intro s
  go_verify [Stack.Top]
go_spec Stack.Top.correct

theorem PushTop.correct : PushTop.spec := by
  intro s x
  go_verify [PushTop]
go_spec PushTop.correct

theorem Counts.Inc.correct : Counts.Inc.spec := by
  intro c k
  go_verify [Counts.Inc]
go_spec Counts.Inc.correct

theorem Counts.Get.correct : Counts.Get.spec := by
  intro c k
  go_verify [Counts.Get]
go_spec Counts.Get.correct

theorem TwiceCount.correct : TwiceCount.spec := by
  intro k
  go_verify [TwiceCount, Counts.Inc, Counts.Get]
go_spec TwiceCount.correct

theorem Total.Add.correct : Total.Add.spec := by
  intro t n
  go_verify [Total.Add]
go_spec Total.Add.correct

theorem Square.Area.correct : Square.Area.spec := by
  intro s
  go_verify [Square.Area]
go_spec Square.Area.correct

theorem NilShape.correct : NilShape.spec := by
  go_verify [NilShape]
go_spec NilShape.correct

theorem AreaOr.correct : AreaOr.spec := by
  intro s d
  go_verify [AreaOr]
go_spec AreaOr.correct

theorem NilSlice.correct : NilSlice.spec := by
  go_verify [NilSlice]
go_spec NilSlice.correct

theorem NilMap.correct : NilMap.spec := by
  go_verify [NilMap]
go_spec NilMap.correct

theorem NilFunc.correct : NilFunc.spec := by
  go_verify [NilFunc]
go_spec NilFunc.correct

theorem CallNil.correct : CallNil.spec := by
  -- NilFunc is a function that panics, so the call panics.
  have h : CallNil = throw (GoError.panic "call of a nil function") := rfl
  rw [CallNil.spec, h]
  vcgen
go_spec CallNil.correct

theorem Describe.correct : Describe.spec := by
  intro x
  go_verify [Describe]
go_spec Describe.correct

theorem IntOr.correct : IntOr.spec := by
  intro x d
  go_verify [IntOr]
go_spec IntOr.correct

theorem MustInt.correct : MustInt.spec := by
  intro x
  go_verify [MustInt]
go_spec MustInt.correct

theorem SumPair.correct : SumPair.spec := by
  intro x
  go_verify [SumPair]
go_spec SumPair.correct

theorem Box.correct : Box.spec := by
  intro n
  go_verify [Box]
go_spec Box.correct

theorem Unbox.correct : Unbox.spec := by
  intro n
  go_verify [Unbox, Box, IntOr]
go_spec Unbox.correct

theorem BoxKinds.correct : BoxKinds.spec := by
  intro i s p c
  vcgen [BoxKinds]
  all_goals (simp [Slice.ofList])
go_spec BoxKinds.correct

theorem Distinct.correct : Distinct.spec := by
  go_verify [Distinct]
go_spec Distinct.correct

theorem CodeOf.correct : CodeOf.spec := by
  intro err
  go_verify [CodeOf]
go_spec CodeOf.correct

theorem Classify.correct : Classify.spec := by
  intro err
  go_verify [Classify]
go_spec Classify.correct

theorem MakeErr.correct : MakeErr.spec := by
  intro c
  go_verify [MakeErr]
go_spec MakeErr.correct

theorem RoundTrip.correct : RoundTrip.spec := by
  intro c
  go_verify [RoundTrip]
go_spec RoundTrip.correct

theorem AsError.correct : AsError.spec := by
  intro x
  go_verify [AsError]
go_spec AsError.correct

theorem WrapErr.correct : WrapErr.spec := by
  intro err
  go_verify [WrapErr]
go_spec WrapErr.correct

theorem IsError.correct : IsError.spec := by
  intro x
  go_verify [IsError]
go_spec IsError.correct

theorem CodeThroughAny.correct : CodeThroughAny.spec := by
  intro c
  go_verify [CodeThroughAny]
go_spec CodeThroughAny.correct

theorem TotalDemo.correct : TotalDemo.spec := by
  go_verify [TotalDemo, Total.Add]
go_spec TotalDemo.correct

theorem AreaOrSquare.correct : AreaOrSquare.spec := by
  intro side d isNil
  go_verify [AreaOrSquare]
go_spec AreaOrSquare.correct

theorem NilShapeIsNil.correct : NilShapeIsNil.spec := by
  go_verify [NilShapeIsNil]
go_spec NilShapeIsNil.correct

theorem Digit.correct : Digit.spec := by
  intro c
  go_verify [Digit]
go_spec Digit.correct

end examples.lang
