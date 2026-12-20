/-
Proofs of the contracts in Stdcalls.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.stdcalls.stdcalls_gen

open Go2Lean Std.WP

namespace examples.stdcalls

theorem FirstRune.correct : FirstRune.spec := by
  intro s
  go_verify [FirstRune]
go_spec FirstRune.correct

theorem FirstRuneOf.correct : FirstRuneOf.spec := by
  intro p
  go_verify [FirstRuneOf]
go_spec FirstRuneOf.correct

theorem LastRune.correct : LastRune.spec := by
  intro s
  go_verify [LastRune]
go_spec LastRune.correct

theorem LastRuneOf.correct : LastRuneOf.spec := by
  intro p
  go_verify [LastRuneOf]
go_spec LastRuneOf.correct

theorem Runes.correct : Runes.spec := by
  intro s
  go_verify [Runes]
go_spec Runes.correct

theorem RunesOf.correct : RunesOf.spec := by
  intro p
  go_verify [RunesOf]
go_spec RunesOf.correct

theorem Width.correct : Width.spec := by
  intro r
  go_verify [Width]
go_spec Width.correct

theorem Encode.correct : Encode.spec := by
  intro r
  go_verify [Encode]
go_spec Encode.correct

theorem AppendTwo.correct : AppendTwo.spec := by
  intro r
  go_verify [AppendTwo]
go_spec AppendTwo.correct

theorem IsValid.correct : IsValid.spec := by
  intro s p
  go_verify [IsValid]
go_spec IsValid.correct

theorem IsValidRune.correct : IsValidRune.spec := by
  intro r
  go_verify [IsValidRune]
go_spec IsValidRune.correct

theorem Starts.correct : Starts.spec := by
  intro b p s
  go_verify [Starts]
go_spec Starts.correct

theorem BitLen.correct : BitLen.spec := by
  intro x
  go_verify [BitLen]
go_spec BitLen.correct

theorem Widths.correct : Widths.spec := by
  intro x
  go_verify [Widths]
go_spec Widths.correct

theorem Zeros.correct : Zeros.spec := by
  intro x y
  go_verify [Zeros]
go_spec Zeros.correct

theorem TrailingZerosOf.correct : TrailingZerosOf.spec := by
  intro x
  go_verify [TrailingZerosOf]
go_spec TrailingZerosOf.correct

theorem Ones.correct : Ones.spec := by
  intro x y
  go_verify [Ones]
go_spec Ones.correct

theorem Rotate.correct : Rotate.spec := by
  intro x y k
  go_verify [Rotate]
go_spec Rotate.correct

theorem AddCarry.correct : AddCarry.spec := by
  intro x y c
  go_verify [AddCarry]
go_spec AddCarry.correct

theorem SubBorrow.correct : SubBorrow.spec := by
  intro x y
  go_verify [SubBorrow]
go_spec SubBorrow.correct

theorem MulFull.correct : MulFull.spec := by
  intro x y
  go_verify [MulFull]
go_spec MulFull.correct

theorem CleanPath.correct : CleanPath.spec := by
  intro p
  go_verify [CleanPath]
go_spec CleanPath.correct

private theorem totalBound (xs : List GoString)
    (h : ∀ i (hi : i < xs.length), xs[i].size < 1073741824) :
    Strings.sizes xs ≤ 1073741824 * xs.length := by
  induction xs with
  | nil => simp [Strings.sizes]
  | cons a xs ih =>
    have head : a.size < 1073741824 := h 0 (by simp)
    have tail := ih fun i hi => h (i+1) (by simpa)
    simp only [Strings.sizes, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem joinBound (parts : Slice GoString)
    (h : (parts.size : Int) < 1073741824 ∧
      ∀ i : Int, 0 ≤ i ∧ i < (parts.size : Int) → ((parts.at! i.toNat).size : Int) < 1073741824) :
    2 * parts.size + Strings.sizes parts.data.toList < 2 ^ 63 := by
  have bound := totalBound parts.data.toList (by
    intro i hi
    have hi' : i < parts.data.size := by simpa using hi
    have hs := h.2 i ⟨by omega, by exact_mod_cast hi'⟩
    simp [Slice.at!, getElem!_pos, hi'] at hs
    rw [Array.getElem_toList]
    omega)
  rw [Array.length_toList] at bound
  simp only [Slice.size] at *
  omega

theorem JoinTwo.correct : JoinTwo.spec := by
  intro a b
  vcgen [JoinTwo]
  case vc1 =>
    simp [Slice.ofList, Strings.sizes, GoString.size, Go2Lean.natCast_eq_cast] at *
    omega
  go_norm
  have := Path.join_size [a, b]
  simp [Slice.ofList, GoString.size] at this ⊢
  omega
go_spec JoinTwo.correct

theorem JoinAll.correct : JoinAll.spec := by
  intro parts
  vcgen [JoinAll]
  case vc1 h => exact joinBound parts h
  all_goals trivial
go_spec JoinAll.correct

theorem SplitPath.correct : SplitPath.spec := by
  intro p
  vcgen [SplitPath]
  go_norm
  have := Path.split_size p
  rw [← ‹(_, _) = Path.split p›] at this
  simp only [GoString.size] at this
  omega
go_spec SplitPath.correct

theorem BaseDir.correct : BaseDir.spec := by
  intro p
  vcgen [BaseDir]
  go_norm
  exact ⟨by go_auto, Path.isAbs_iff_int p⟩
go_spec BaseDir.correct

theorem Extension.correct : Extension.spec := by
  intro p
  vcgen [Extension]
  go_norm
  rcases Path.ext_spec p with h | h
  · left; simp only [GoString.size] at h; omega
  · right; simp [h]; rfl
go_spec Extension.correct

theorem Absolute.correct : Absolute.spec := by
  intro p
  vcgen [Absolute]
  go_norm
  rename_i b hb
  subst hb
  simp only [Int.toNat_zero]
  exact Path.isAbs_iff_int p
go_spec Absolute.correct

theorem IsIdentStart.correct : IsIdentStart.spec := by
  intro r
  go_verify [IsIdentStart]
go_spec IsIdentStart.correct

theorem IsDecimal.correct : IsDecimal.spec := by
  intro r
  go_verify [IsDecimal]
go_spec IsDecimal.correct

theorem IsBlank.correct : IsBlank.spec := by
  intro r
  go_verify [IsBlank]
go_spec IsBlank.correct

theorem Upper.correct : Upper.spec := by
  intro r
  go_verify [Upper]
go_spec Upper.correct

theorem Lower.correct : Lower.spec := by
  intro r
  go_verify [Lower]
go_spec Lower.correct

theorem Title.correct : Title.spec := by
  intro r
  go_verify [Title]
go_spec Title.correct

theorem Kind.correct : Kind.spec := by
  intro r
  go_verify [Kind]
go_spec Kind.correct

theorem Class.correct : Class.spec := by
  intro r
  go_verify [Class]
go_spec Class.correct

theorem TitleOf.correct : TitleOf.spec := by
  intro r
  go_verify [TitleOf]
go_spec TitleOf.correct

theorem FileClean.correct : FileClean.spec := by
  intro p
  go_verify [FileClean]
go_spec FileClean.correct

theorem FileJoin.correct : FileJoin.spec := by
  intro dir name
  vcgen [FileJoin]
  case vc1 =>
    simp [Slice.ofList, Strings.sizes, GoString.size, Go2Lean.natCast_eq_cast] at *
    omega
  go_norm
  have := Path.join_size [dir, name]
  simp [Slice.ofList, GoString.size] at this ⊢
  omega
go_spec FileJoin.correct

theorem FileJoinAll.correct : FileJoinAll.spec := by
  intro parts
  vcgen [FileJoinAll]
  case vc1 h => exact joinBound parts h
  all_goals trivial
go_spec FileJoinAll.correct

theorem FileSplit.correct : FileSplit.spec := by
  intro p
  vcgen [FileSplit]
  go_norm
  have := Path.split_size p
  rw [← ‹(_, _) = Path.split p›] at this
  simp only [GoString.size] at this
  omega
go_spec FileSplit.correct

theorem FileBaseDir.correct : FileBaseDir.spec := by
  intro p
  vcgen [FileBaseDir]
  go_norm
  exact ⟨by go_auto, Path.isAbs_iff_int p⟩
go_spec FileBaseDir.correct

theorem FileExt.correct : FileExt.spec := by
  intro p
  vcgen [FileExt]
  go_norm
  rcases Path.ext_spec p with h | h
  · left; simp only [GoString.size] at h; omega
  · right; simp [h]; rfl
go_spec FileExt.correct

theorem Slashes.correct : Slashes.spec := by
  intro p
  go_verify [Slashes]
go_spec Slashes.correct

theorem RoundTrip16.correct : RoundTrip16.spec := by
  intro v
  -- The bytes that Put writes give back v.
  vcgen [RoundTrip16]
  case vc4 =>
    rename_i b0 hb0 b1 hput r hr
    rw [hput.2, Binary.valueOf_take_bytesOf] at hr
    have := UInt16.toNat_lt v
    simp only [Nat.reducePow] at hr this
    have e : r = v := UInt16.toNat_inj.1 (by omega)
    subst e
    rfl
  all_goals go_auto
go_spec RoundTrip16.correct

theorem RoundTrip32.correct : RoundTrip32.spec := by
  intro v
  -- The bytes that Put writes give back v.
  vcgen [RoundTrip32]
  case vc4 =>
    rename_i b0 hb0 b1 hput r hr
    rw [hput.2, Binary.valueOf_take_bytesOf] at hr
    have := UInt32.toNat_lt v
    simp only [Nat.reducePow] at hr this
    have e : r = v := UInt32.toNat_inj.1 (by omega)
    subst e
    rfl
  all_goals go_auto
go_spec RoundTrip32.correct

theorem RoundTrip64.correct : RoundTrip64.spec := by
  intro v
  -- The bytes that Put writes give back v.
  vcgen [RoundTrip64]
  case vc4 =>
    rename_i b0 hb0 b1 hput r hr
    rw [hput.2, Binary.valueOf_take_bytesOf] at hr
    have := UInt64.toNat_lt v
    simp only [Nat.reducePow] at hr this
    have e : r = v := UInt64.toNat_inj.1 (by omega)
    subst e
    rfl
  all_goals go_auto
go_spec RoundTrip64.correct

theorem Frame.correct : Frame.spec := by
  intro payload
  go_verify [Frame]
go_spec Frame.correct

theorem FrameLen.correct : FrameLen.spec := by
  intro b
  go_verify [FrameLen]
go_spec FrameLen.correct

theorem Read16.correct : Read16.spec := by
  intro b
  -- A short slice panics, which the contract permits.
  exact GoM.triple_true _
go_spec Read16.correct

theorem Write64.correct : Write64.spec := by
  intro b v
  -- A short slice panics, which the contract permits.
  exact GoM.triple_true _
go_spec Write64.correct

theorem HexRoundTrip.correct : HexRoundTrip.spec := by
  intro b
  go_verify [HexRoundTrip]
go_spec HexRoundTrip.correct

theorem HexText.correct : HexText.spec := by
  intro b
  go_verify [HexText]
go_spec HexText.correct

theorem HexInto.correct : HexInto.spec := by
  intro src
  go_verify [HexInto]
go_spec HexInto.correct

theorem HexFrom.correct : HexFrom.spec := by
  intro src
  -- The pairs of src make at most len(src)/2 bytes.
  have := Hex.length_decodeList src.data.toList
  simp only [Array.length_toList] at this
  go_verify [HexFrom]
go_spec HexFrom.correct

theorem HexOdd.correct : HexOdd.spec := by
  intro s
  go_verify [HexOdd]
go_spec HexOdd.correct

end examples.stdcalls
