/-
Proofs of the contracts of package url.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Go2Lean.Gen.Url

open Go2Lean Std.WP

namespace Go2Lean.Url

set_option maxHeartbeats 2000000 in
/-- The kernel checks the translated table and bit test for every byte. -/
theorem ishex_eq (c : UInt8) : ishex c = pure (isHex c) := by
  have h : ∀ i : Fin 256, (ishex (.ofFin i)).toOption = some (isHex (.ofFin i)) := by
    decide +kernel
  have hc : (ishex c).toOption = some (isHex c) := h c.toFin
  cases he : ishex c <;> simp [he, Except.toOption] at hc
  rw [hc]; rfl

/-- The port and Go's arithmetic agree on the domain of unhex. -/
theorem unhexByte_eq (c : UInt8) (ok : isHex c = true) :
    unhexByte c = pure (unhex c) := by
  have h : ∀ i : Fin 256, isHex (.ofFin i) = true →
      (unhexByte (.ofFin i)).toOption = some (unhex (.ofFin i)) := by decide +kernel
  have hc : (unhexByte c).toOption = some (unhex c) := h c.toFin ok
  cases he : unhexByte c <;> simp [he, Except.toOption] at hc
  rw [hc]; rfl

private theorem allBytes {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (.ofFin i)) :
    ∀ c : UInt8, P c := fun c => h c.toFin

theorem ishex.correct : ishex.spec := by
  intro c
  rw [ishex_eq]
  vcgen
  all_goals revert c; apply allBytes; decide +kernel
go_spec ishex.correct

theorem unhexByte.correct : unhexByte.spec := by
  intro c
  vcgen [unhexByte]
  all_goals revert c; apply allBytes; decide +kernel
go_spec unhexByte.correct

private theorem escape_decision (mode : encoding) (m : Mode)
    (h : ∀ i : Fin 256, (shouldEscapeByte (.ofFin i) mode).toOption =
      some (shouldEscape (.ofFin i) m)) (c : UInt8) :
    shouldEscapeByte c mode = pure (shouldEscape c m) := by
  have hc : (shouldEscapeByte c mode).toOption = some (shouldEscape c m) := h c.toFin
  cases he : shouldEscapeByte c mode <;> simp [he, Except.toOption] at hc
  rw [hc]; rfl

set_option maxHeartbeats 5000000 in
/-- The translated encodeQueryComponent bit agrees with the query escape decision. -/
theorem shouldEscapeByte_query_eq (c : UInt8) :
    shouldEscapeByte c 32 = pure (shouldEscape c .queryComponent) :=
  escape_decision 32 .queryComponent (by decide +kernel) c

set_option maxHeartbeats 5000000 in
/-- PathEscape uses encodePathSegment, so even a slash must be escaped. -/
theorem shouldEscapeByte_pathSegment_eq (c : UInt8) :
    shouldEscapeByte c 2 = pure (shouldEscape c .pathSegment) :=
  escape_decision 2 .pathSegment (by decide +kernel) c

set_option maxHeartbeats 5000000 in
theorem shouldEscapeByte.correct : shouldEscapeByte.spec := by
  intro c mode
  refine Std.triple_of fun h => ?_
  rcases h with h | h
  · have hm : mode = 32 := UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    subst mode
    refine ⟨_, shouldEscapeByte_query_eq c, ?_⟩
    revert c; apply allBytes; decide +kernel
  · have hm : mode = 2 := UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    subst mode
    refine ⟨_, shouldEscapeByte_pathSegment_eq c, ?_⟩
    revert c; apply allBytes; decide +kernel
go_spec shouldEscapeByte.correct

set_option maxHeartbeats 10000000 in
/-- The source switch emits exactly the bytes of the model, including
the query space exception and both uppercase hex digits. -/
theorem escapeByte_eq (c : UInt8) (mode : encoding) (h : mode = 32 ∨ mode = 2) :
    ((escapeByte c mode).toOption.map (fun s => s.data.toList)) =
      some (escape [c] (if mode = 32 then .queryComponent else .pathSegment)) := by
  rcases h with rfl | rfl <;> revert c <;> apply allBytes <;> decide +kernel

theorem escapeByte.correct : escapeByte.spec := by
  intro c mode
  refine Std.triple_of fun h => ?_
  have hm : mode = 32 ∨ mode = 2 := by
    rcases h with h | h
    · left; exact UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    · right; exact UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
  have he := escapeByte_eq c mode hm
  cases hr : escapeByte c mode with
  | error e => simp [hr, Except.toOption] at he
  | ok s =>
    simp [hr, Except.toOption] at he
    refine ⟨s, rfl, ?_⟩
    have hl := congrArg List.length he
    simp only [GoString.size, Array.length_toList, escape, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hl ⊢
    rw [hl]
    repeat' first | split | simp
go_spec escapeByte.correct

theorem escapeString.correct : escapeString.spec := by
  intro s mode
  go_verify [escapeString]
go_spec escapeString.correct

/-- Combine the source contract with the single-byte equality so that the
loop can establish both the concatenation bound and the new prefix. -/
private theorem escapeByte_full_spec (c : UInt8) (mode : encoding) (hm : mode = 32 ∨ mode = 2) :
    ⦃ True ⦄ escapeByte c mode ⦃ fun r =>
      r.data.toList = escape [c] (if mode = 32 then .queryComponent else .pathSegment) ∧
      1 ≤ r.size ∧ r.size ≤ 3 ⦄ := by
  refine Std.triple_of fun _ => ?_
  have he := escapeByte_eq c mode hm
  obtain ⟨r, hr, hsize⟩ := GoM.ok_of_triple (escapeByte.correct c mode) (by
    rcases hm with rfl | rfl <;> decide)
  simp [hr, Except.toOption] at he
  exact ⟨r, hr, he, by omega⟩

/-- The invariant is an annotation erased by the definition of the WP
gadget. Strengthening it therefore preserves the generated program by
reflexivity. Keep the original bounds, exit condition and decreasing
measure while tracking the exact bytes produced so far. -/
private theorem escapeString_strengthen (s : GoString) (mode : encoding) (loop : Lean.Loop)
    (init : GoString × Int64)
    (step : Unit → GoString × Int64 → GoM (ForInStep (GoString × Int64)))
    (inv : WhileInvariant (GoString × Int64) Prop) (measure : GoString × Int64 → Nat) :
    Gadget.forInLoopWithInvariantAndVariant loop init step inv measure =
      Gadget.forInLoopWithInvariantAndVariant loop init step
        (WhileInvariant.mk fun done (out, i) =>
          inv done (out, i) ∧
          out.data.toList = escape (s.data.toList.take i.toInt.toNat)
            (if mode = 32 then .queryComponent else .pathSegment)) measure := rfl

/-- The output contains exactly the escaped bytes. At exit the prefix
tracked by the invariant covers the entire input. -/
theorem escapeString_bytes (s : GoString) (mode : encoding) (hm : mode = 32 ∨ mode = 2)
    (hs : s.size ≤ 3074457345618258602) :
    ⦃ True ⦄ escapeString s mode
    ⦃ fun r => r.data.toList = escape s.data.toList
      (if mode = 32 then .queryComponent else .pathSegment) ⦄ := by
  simp only [escapeString]
  rw [escapeString_strengthen s mode]
  have hbyte := fun c => escapeByte_full_spec c mode hm
  vcgen [hbyte]
  all_goals simp only [WhileInvariant.mk] at *
  case vc1 => go_norm; simp [escape]
  case vc2 h =>
    go_norm
    have hi : s.data.toList.length ≤ i.toInt.toNat := by rw [Array.length_toList]; omega
    simpa only [List.take_of_length_le hi] using h.2
  case vc3 => go_norm; omega
  case vc4 => go_norm; omega
  case vc5 => go_norm; omega
  case vc6 mb inv hi c hc chunk hchunk next hnext =>
    -- One step appends exactly the escape of the byte at the old index.
    go_norm
    refine ⟨by omega, by omega, ?_⟩
    have idx : i.toInt.toNat < s.data.size := by omega
    have hin : i.toInt.toNat < s.data.toList.length := by simpa using idx
    have step : (i.toInt + 1).toNat = i.toInt.toNat + 1 := by omega
    rw [hnext.1, Array.toList_append, inv.2.2, hchunk.1, hc, getElem!_pos s.data _ idx,
      step, List.take_succ_eq_append_getElem hin, Array.getElem_toList]
    simp only [escape, List.flatMap_append]
  case vc7 mb inv hi =>
    go_norm
    exact ⟨by omega, inv.2.2⟩

private theorem ofBytes_data_toList (s : GoString) :
    GoString.ofBytes s.data.toList = s := by
  simp [GoString.ofBytes, s.size_lt]

/-- The translated loop computes the full port result for every string
in the source contract, including arbitrary invalid UTF-8. -/
theorem escapeString_eq (s : GoString) (mode : encoding) (hm : mode = 32 ∨ mode = 2)
    (hs : s.size ≤ 3074457345618258602) :
    escapeString s mode = .ok (GoString.ofBytes
      (escape s.data.toList (if mode = 32 then .queryComponent else .pathSegment))) := by
  obtain ⟨r, hr, he⟩ := GoM.ok_of_triple (escapeString_bytes s mode hm hs) trivial
  rw [hr, ← he, ofBytes_data_toList]

/-- Query escaping, with spaces encoded as plus signs. -/
theorem escapeString_query_eq (s : GoString) (hs : s.size ≤ 3074457345618258602) :
    escapeString s 32 = Std.urlQueryEscape s :=
  escapeString_eq s 32 (Or.inl rfl) hs

/-- Path segment escaping, including percent escapes for slashes. -/
theorem escapeString_pathSegment_eq (s : GoString) (hs : s.size ≤ 3074457345618258602) :
    escapeString s 2 = Std.urlPathEscape s :=
  escapeString_eq s 2 (Or.inr rfl) hs

end Go2Lean.Url
