/-
Proofs of the contracts in Textbytes.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.textbytes.textbytes_gen

open Go2Lean Std.WP

namespace examples.textbytes

theorem Equal.correct : Equal.spec := by
  intro a b
  go_verify [Equal]
go_spec Equal.correct

theorem Compare.correct : Compare.spec := by
  intro a b
  go_verify [Compare]
go_spec Compare.correct

theorem SameText.correct : SameText.spec := by
  intro a b
  go_verify [SameText]
go_spec SameText.correct

theorem HasPrefix.correct : HasPrefix.spec := by
  intro s «prefix»
  go_verify [HasPrefix]
go_spec HasPrefix.correct

theorem HasSuffix.correct : HasSuffix.spec := by
  intro s suffix
  go_verify [HasSuffix]
go_spec HasSuffix.correct

theorem Contains.correct : Contains.spec := by
  intro s sub
  go_verify [Contains]
go_spec Contains.correct

theorem Index.correct : Index.spec := by
  intro s sep
  go_verify [Index]
go_spec Index.correct

theorem LastIndex.correct : LastIndex.spec := by
  intro s sep
  go_verify [LastIndex]
go_spec LastIndex.correct

theorem IndexByte.correct : IndexByte.spec := by
  intro s c
  go_verify [IndexByte]
go_spec IndexByte.correct

theorem Count.correct : Count.spec := by
  intro s sep
  go_verify [Count]
go_spec Count.correct

theorem TrimSpaceLen.correct : TrimSpaceLen.spec := by
  intro s
  go_verify [TrimSpaceLen]
go_spec TrimSpaceLen.correct

theorem TrimSpace.correct : TrimSpace.spec := by
  intro s
  go_verify [TrimSpace]
go_spec TrimSpace.correct

theorem TrimPrefixLen.correct : TrimPrefixLen.spec := by
  intro s «prefix»
  vcgen [TrimPrefixLen]
  case vc1 r h hp =>
    have := (h.2.1 hp).2
    simp only [Slice.toInt_len, Slice.size_eq, Go2Lean.natCast_eq_cast] at *
    omega
  case vc2 r h hp =>
    rw [h.2.2.1 (by simpa using hp), Slice.toInt_len]
go_spec TrimPrefixLen.correct

theorem TrimSuffixLen.correct : TrimSuffixLen.spec := by
  intro s suffix
  vcgen [TrimSuffixLen]
  case vc1 r h hp =>
    have := (h.2.1 hp).2
    simp only [Slice.toInt_len, Slice.size_eq, Go2Lean.natCast_eq_cast] at *
    omega
  case vc2 r h hp =>
    rw [h.2.2.1 (by simpa using hp), Slice.toInt_len]
go_spec TrimSuffixLen.correct

theorem TrimSuffix.correct : TrimSuffix.spec := by
  intro s suffix
  go_verify [TrimSuffix]
go_spec TrimSuffix.correct

theorem Trim.correct : Trim.spec := by
  intro s cutset
  vcgen [Trim]
  case vc1 r h =>
    simp only [GoString.data_ofSlice, Go2Lean.natCast_eq_cast]
    exact_mod_cast h.2.1
  case vc2 r h _ =>
    rw [h.2.2 ((GoString.eq_default_iff _).1 ‹_›)]
    rfl
go_spec Trim.correct

theorem TrimLeft.correct : TrimLeft.spec := by
  intro s cutset
  go_verify [TrimLeft]
go_spec TrimLeft.correct

theorem TrimRight.correct : TrimRight.spec := by
  intro s cutset
  go_verify [TrimRight]
go_spec TrimRight.correct

theorem SplitCount.correct : SplitCount.spec := by
  intro s sep
  go_verify [SplitCount]
go_spec SplitCount.correct

theorem FirstField.correct : FirstField.spec := by
  intro s sep
  go_verify [FirstField]
go_spec FirstField.correct

theorem Words.correct : Words.spec := by
  intro s
  go_verify [Words]
go_spec Words.correct

theorem Join2.correct : Join2.spec := by
  intro a b sep
  vcgen [Join2]
  case vc1 h =>
    rw [Bytes.sizes_ofList]
    simp only [Go2Lean.natCast_eq_cast, Slice.size_eq, GoString.size_eq, Slice.ofList, List.size_toArray, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Bytes.size_toSlice] at *
    omega
  case vc2 h r hr =>
    have := hr.2
    rw [Bytes.sizes_ofList] at this
    simp only [Slice.toInt_len, Slice.size_eq, GoString.size_eq, Go2Lean.natCast_eq_cast, Slice.ofList, List.size_toArray, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Bytes.size_toSlice] at *
    omega
go_spec Join2.correct

theorem Repeat.correct : Repeat.spec := by
  intro s n
  go_verify [Repeat]
go_spec Repeat.correct

theorem ToLower.correct : ToLower.spec := by
  intro s
  go_verify [ToLower]
go_spec ToLower.correct

theorem ToUpper.correct : ToUpper.spec := by
  intro s
  go_verify [ToUpper]
go_spec ToUpper.correct

theorem EqualFold.correct : EqualFold.spec := by
  intro s t
  go_verify [EqualFold]
go_spec EqualFold.correct

theorem RuneSearch.correct : RuneSearch.spec := by
  intro s r chars c
  go_verify [RuneSearch]
go_spec RuneSearch.correct

theorem CutAll.correct : CutAll.spec := by
  intro s sep
  go_verify [CutAll]
go_spec CutAll.correct

theorem SplitNCount.correct : SplitNCount.spec := by
  intro s sep n
  go_verify [SplitNCount]
go_spec SplitNCount.correct

theorem ReplaceBytes.correct : ReplaceBytes.spec := by
  intro s old new n
  go_verify [ReplaceBytes]
go_spec ReplaceBytes.correct

theorem Valid.correct : Valid.spec := by
  intro s r
  go_verify [Valid]
go_spec Valid.correct

theorem RuneCount.correct : RuneCount.spec := by
  intro s
  go_verify [RuneCount]
go_spec RuneCount.correct

theorem SpaceSearch.correct : SpaceSearch.spec := by
  intro s
  go_verify [SpaceSearch]
go_spec SpaceSearch.correct

theorem TrimSpaces.correct : TrimSpaces.spec := by
  intro s
  go_verify [TrimSpaces]
go_spec TrimSpaces.correct

theorem Shout.correct : Shout.spec := by
  intro s
  vcgen [Shout]
  -- The mapping function returns a value for each rune.
  case vc1 => split <;> exact GoM.returns_pure _
  all_goals (go_norm <;> grind)
go_spec Shout.correct

theorem SplitAfterCount.correct : SplitAfterCount.spec := by
  intro s sep n
  go_verify [SplitAfterCount]
go_spec SplitAfterCount.correct

theorem CloneLen.correct : CloneLen.spec := by
  intro s
  go_verify [CloneLen]
go_spec CloneLen.correct

theorem ScanLine.correct : ScanLine.spec := by
  intro data eof
  go_verify [ScanLine]
go_spec ScanLine.correct

theorem ScanByte.correct : ScanByte.spec := by
  intro data eof
  go_verify [ScanByte]
go_spec ScanByte.correct

theorem ScanRune.correct : ScanRune.spec := by
  intro data eof
  go_verify [ScanRune]
go_spec ScanRune.correct

theorem ScanWord.correct : ScanWord.spec := by
  intro data eof
  go_verify [ScanWord]
go_spec ScanWord.correct

end examples.textbytes

-- Missing continuation bytes can still complete the maximum Unicode scalar.
#guard Std.incompleteRune #[0xf4, 0x8f, 0xbf]
#guard !Std.incompleteRune #[0xf4, 0x90]
#guard !Std.incompleteRune #[0xf0, 0x90, 0x7f]
#guard !Std.incompleteRune #[0xed, 0xa0]
#guard !Std.incompleteRune #[0xe0, 0x9f]
#guard !Std.incompleteRune #[0xf0, 0x90, 0x80, 0x80]
