/-
Proofs of the contracts in Regexps.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.regexps.regexps_gen

open Go2Lean Std.WP

namespace examples.regexps

theorem WhereBytes.correct : WhereBytes.spec := by
  intro pattern_1 b
  go_verify [WhereBytes]
go_spec WhereBytes.correct

theorem Valid.correct : Valid.spec := by
  intro pattern
  go_verify [Valid]
go_spec Valid.correct

theorem Matches.correct : Matches.spec := by
  intro pattern s
  go_verify [Matches]
go_spec Matches.correct

theorem MatchesDirect.correct : MatchesDirect.spec := by
  intro pattern s
  go_verify [MatchesDirect]
go_spec MatchesDirect.correct

theorem First.correct : First.spec := by
  intro pattern s
  go_verify [First]
go_spec First.correct

theorem Groups.correct : Groups.spec := by
  intro pattern s
  go_verify [Groups]
go_spec Groups.correct

theorem GroupCount.correct : GroupCount.spec := by
  intro pattern
  go_verify [GroupCount]
go_spec GroupCount.correct

theorem GroupsOK.correct : GroupsOK.spec := by
  intro pattern s
  go_verify [GroupsOK]
go_spec GroupsOK.correct

theorem Where.correct : Where.spec := by
  intro pattern s
  go_verify [Where]
go_spec Where.correct

theorem WhereGroups.correct : WhereGroups.spec := by
  intro pattern s
  go_verify [WhereGroups]
go_spec WhereGroups.correct

theorem All.correct : All.spec := by
  intro pattern s n
  go_verify [All]
go_spec All.correct

theorem Replace.correct : Replace.spec := by
  intro pattern s
  go_verify [Replace]
go_spec Replace.correct

theorem ReplaceBraces.correct : ReplaceBraces.spec := by
  intro pattern s
  go_verify [ReplaceBraces]
go_spec ReplaceBraces.correct

theorem ReplaceLiteral.correct : ReplaceLiteral.spec := by
  intro pattern s
  go_verify [ReplaceLiteral]
go_spec ReplaceLiteral.correct

theorem Quote.correct : Quote.spec := by
  intro s
  go_verify [Quote]
go_spec Quote.correct

theorem QuotedMatches.correct : QuotedMatches.spec := by
  intro s
  go_verify [QuotedMatches]
go_spec QuotedMatches.correct

theorem Source.correct : Source.spec := by
  intro pattern
  go_verify [Source]
go_spec Source.correct

theorem Version.correct : Version.spec := by
  intro s
  go_verify [Version]
go_spec Version.correct

theorem Named.correct : Named.spec := by
  intro s
  go_verify [Named]
go_spec Named.correct

theorem pattern.correct : pattern.spec := by
  intro i
  go_verify [pattern]
go_spec pattern.correct

theorem text.correct : text.spec := by
  intro j
  go_verify [text]
go_spec text.correct

set_option maxHeartbeats 2000000 in
theorem Battery.correct : Battery.spec := by
  intro s
  go_verify [Battery]
go_spec Battery.correct

theorem Octal.correct : Octal.spec := by
  intro s
  go_verify [Octal]
go_spec Octal.correct

theorem SameName.correct : SameName.spec := by
  intro s
  go_verify [SameName]
go_spec SameName.correct

theorem limitPattern.correct : limitPattern.spec := by
  intro i
  go_verify [limitPattern]
go_spec limitPattern.correct

theorem Limits.correct : Limits.spec := by
  go_verify [Limits]
go_spec Limits.correct

theorem Split.correct : Split.spec := by
  intro pattern_1 s n
  vcgen [Split]
  all_goals first | (simp_all; done) | omega | skip
  rename_i h hn
  rw [Re.splitLimit, ite_eq_right (by omega)] at h
  have bound := Int.ofNat_le.mpr h
  rw [Int.toNat_of_nonneg hn] at bound
  exact bound
go_spec Split.correct

theorem SplitEmpty.correct : SplitEmpty.spec := by
  intro s n
  go_verify [SplitEmpty]
go_spec SplitEmpty.correct

theorem SplitZero.correct : SplitZero.spec := by
  intro s
  vcgen [SplitZero] <;> simp_all [Re.splitLimit]
go_spec SplitZero.correct

theorem MatchBytes.correct : MatchBytes.spec := by
  intro pattern_1 b
  vcgen [MatchBytes]
  all_goals cases (‹Option Regexp›) <;> simp_all [GoString.ofSlice]
go_spec MatchBytes.correct

theorem GroupOffsets.correct : GroupOffsets.spec := by
  intro pattern_1 b
  go_verify [GroupOffsets]
go_spec GroupOffsets.correct

theorem LiteralBytes.correct : LiteralBytes.spec := by
  intro pattern_1 src repl
  vcgen [LiteralBytes]
  all_goals cases (‹Option Regexp›) <;> simp_all
  all_goals simp only [Go2Lean.natCast_eq_cast] at * <;> omega
go_spec LiteralBytes.correct

theorem ExpandBytes.correct : ExpandBytes.spec := by
  intro pattern_1 src repl
  vcgen [ExpandBytes]
  all_goals cases (‹Option Regexp›) <;> simp_all
  all_goals simp only [Go2Lean.natCast_eq_cast] at * <;> omega
go_spec ExpandBytes.correct

theorem AllGroups.correct : AllGroups.spec := by
  intro pattern_1 s n
  vcgen [AllGroups]
  all_goals cases (‹Option Regexp›) <;> simp_all
go_spec AllGroups.correct

theorem AllOffsets.correct : AllOffsets.spec := by
  intro pattern_1 b n groups
  vcgen [AllOffsets]
  all_goals cases (‹Option Regexp›) <;> simp_all
go_spec AllOffsets.correct

theorem HexMatches.correct : HexMatches.spec := by
  intro s
  go_verify [HexMatches]
go_spec HexMatches.correct

theorem Capture.correct : Capture.spec := by
  intro pattern_1 key i
  go_verify [Capture]
go_spec Capture.correct

theorem NameCount.correct : NameCount.spec := by
  intro pattern_1
  go_verify [NameCount]
go_spec NameCount.correct

theorem DuplicateCapture.correct : DuplicateCapture.spec := by
  intro i
  go_verify [DuplicateCapture]
go_spec DuplicateCapture.correct

theorem IsSHA.correct : IsSHA.spec := by
  intro s
  go_verify [IsSHA]
go_spec IsSHA.correct

theorem IsSSH.correct : IsSSH.spec := by
  intro s
  go_verify [IsSSH]
go_spec IsSSH.correct

theorem FoundBytes.correct : FoundBytes.spec := by
  intro pattern_1 b
  go_verify [FoundBytes]
go_spec FoundBytes.correct

theorem FoundAllBytes.correct : FoundAllBytes.spec := by
  intro pattern_1 b n
  go_verify [FoundAllBytes]
go_spec FoundAllBytes.correct

theorem FoundSubmatchBytes.correct : FoundSubmatchBytes.spec := by
  intro pattern_1 b
  go_verify [FoundSubmatchBytes]
go_spec FoundSubmatchBytes.correct

theorem FoundAllSubmatchBytes.correct : FoundAllSubmatchBytes.spec := by
  intro pattern_1 b n
  go_verify [FoundAllSubmatchBytes]
go_spec FoundAllSubmatchBytes.correct

theorem LongestMatch.correct : LongestMatch.spec := by
  intro pattern_1 s longest
  go_verify [LongestMatch]
go_spec LongestMatch.correct

theorem LongestAll.correct : LongestAll.spec := by
  intro pattern_1 s
  go_verify [LongestAll]
go_spec LongestAll.correct

theorem posixPattern.correct : posixPattern.spec := by
  intro i
  go_verify [posixPattern]
go_spec posixPattern.correct

theorem PosixClasses.correct : PosixClasses.spec := by
  intro i s
  go_verify [PosixClasses]
go_spec PosixClasses.correct

theorem longestPattern.correct : longestPattern.spec := by
  intro i
  go_verify [longestPattern]
go_spec longestPattern.correct

theorem LongestTable.correct : LongestTable.spec := by
  intro i s
  go_verify [LongestTable]
go_spec LongestTable.correct

theorem MarkRuns.correct : MarkRuns.spec := by
  intro s
  have bound (r : Regexp) :
      (Re.callbackBytes r s fun m =>
        if m.len = 0 then pure (GoString.ofList [124])
        else pure (GoString.ofList [36, 49])).length ≤ s.size + (s.size + 1) * 2 := by
    apply Re.callbackBytes_length
    intro m
    split <;> decide
  vcgen [MarkRuns]
  · go_norm
  · rename_i _ _ hr
    exact hr.1
  · split <;> exact ⟨_, rfl⟩
  · rename_i hs _ _ r _
    refine Nat.lt_of_le_of_lt (bound r) ?_
    change s.data.size ≤ (3074457345618258601 : Int) at hs
    change s.data.size + (s.data.size + 1) * 2 < 2 ^ 63
    omega
  · rename_i _ re hr out hout
    cases re with
    | none => exact (hr.1 rfl).elim
    | some r =>
      have h := bound r
      rw [← hout r rfl, Array.length_toList] at h
      change out.data.size ≤ s.data.size + (s.data.size + 1) * 2 at h
      change (out.data.size : Int) ≤ 3 * (s.data.size : Int) + 2
      omega
go_spec MarkRuns.correct

end examples.regexps

-- Go consumes the entire unbraced reference before deciding whether it is numeric.
#guard (Re.extract "1é".toUTF8.toList).map (·.2.1) == some (-1)
#guard (Re.extract "1٢".toUTF8.toList).map (·.2.1) == some (-1)
#guard (Re.extract "{1}é".toUTF8.toList).map (·.2.1) == some 1
#guard (Re.extract "123456789".toUTF8.toList).map (·.2.1) == some 123456789
#guard (Re.extract "1234567890".toUTF8.toList).map (·.2.1) == some (-1)

-- Hexadecimal escapes stop at the closing brace or after two digits.
#guard Re.hexEscape "4Af".toUTF8.toList == some (74, [102])
#guard Re.hexEscape "{000010ffff}!".toUTF8.toList == some (0x10ffff, [33])
#guard Re.hexEscape "{110000}".toUTF8.toList == none
#guard Re.hexEscape "{}".toUTF8.toList == none
#guard Re.hexEscape "{12".toUTF8.toList == none
#guard Re.hexEscape "aG".toUTF8.toList == none
#guard Re.repeatsOk 30 "\\x{1001}{2}".toUTF8.toList [] 0 0

-- The empty name succeeds even on a nil receiver.
#guard match Std.regexpSubexpIndex none default with
  | .ok i => i == -1
  | _ => false

-- The unmatched opening parenthesis fails the same validity check.
example : (Re.compile (GoString.ofList [40])).toBool = false := by go_norm
