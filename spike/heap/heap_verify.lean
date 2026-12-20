import spike.heap.heap_translated
open Go2Lean Std.WP

/-! The proofs of the contracts of the heap spike (issues #89 and #90).

The contracts are in the Go code (`list.go`, `lru.go`) as `//lean:`
comments, and go2lean translates them (`heap_translated.lean`): each
`F.spec` is a triple over the heap `h0` at the call, with the default frame
of `F` (the stores and fields that `F` does not write). The predicates of
the contracts (`List.nodes`, `List.ok`, `LRU.ok`, …) are `//lean:def`
functions. `go_spec F.correct` makes the form of the contract that `vcgen`
uses at a call, and `go_mem` names the facts of each verification
condition: `hRemove` and `hPushFront` are the postconditions of the calls,
`hif` the branch conditions, `hsome` the address of a pointer. -/

namespace spike.heap

/-! ## Lemmas about `List.ok` -/

theorem List.ok_elim {h : Mem} {l : Option (Ref List)} (hok : List.ok h l) :
    h.heapNode.dseg Node.next Node.prev (Heap.at! h l).head none (List.nodes h l) none ∧
      (List.nodes h l).Nodup ∧ (∀ q ∈ List.nodes h l, h.heapNode.valid q) ∧
      (Heap.at! h l).tail = (List.nodes h l).getLast? ∧
      (Heap.at! h l).n.toInt = (List.nodes h l).length := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hok
  exact ⟨h1, h2, h3, h4, h5⟩

theorem List.ok_intro {h : Mem} {l : Option (Ref List)} (ns : _root_.List (Ref Node))
    (hd : h.heapNode.dseg Node.next Node.prev (Heap.at! h l).head none ns none) (hnd : ns.Nodup)
    (hv : h.heapNode.allValid ns) (ht : (Heap.at! h l).tail = ns.getLast?)
    (hn : (Heap.at! h l).n.toInt = ns.length) : List.has h l ns := by
  have e : List.nodes h l = ns := Store.reach_eq_of_dseg _ _ _ ns _ _ hd hnd hv
  refine ⟨⟨(Store.dlist_iff _ _ _ _ _).mpr ⟨ns, hd, hnd, hv⟩, ?_, ?_⟩, e⟩ <;> rw [e] <;> assumption

/-- Proves a goal `List.ok h l` or `List.nodes h l = ns` after the writes
of a function, from `List.ok_intro` with the new list of nodes: the links
of the nodes that were written, the frame lemmas for the others, and the
length. -/
macro "list_ok" : tactic => `(tactic|
  (refine List.ok_intro _ ?_ ?_ ?_ ?_ ?_ <;>
      simp_all [Heap.at!, Store.dseg_write_not_mem, Store.dseg_append] <;>
      (try (simp_all [Store.allValid, Store.valid]; done)) <;>
      (try (rw [Int.bmod_eq_of_le] <;> omega)); done))

theorem List.PushFront.correct : List.PushFront.spec := by
  intro l n h0
  apply Heap.triple_at
  rintro ⟨⟨⟨⟨⟨rl, rfl, hvl⟩, ⟨rn, rfl, hvn⟩⟩, hok⟩, hrn⟩, hlen⟩
  simp only [List.contains, Option.some.injEq, exists_eq_left'] at hrn
  simp only [cons, Option.toList_some, List.singleton_append]
  obtain ⟨hd, hnd, hv, ht, hn⟩ := List.ok_elim hok
  generalize List.nodes h0 (some rl) = ns at *
  simp only [Heap.at!_some, Mem.store_List] at hd ht hn
  cases ns with
  | nil =>
    simp only [Store.dseg_nil] at hd
    vcgen [List.PushFront]
    all_goals go_heap_simp
    all_goals try ((repeat' split) <;> simp_all; done)
    all_goals list_ok
  | cons r ns =>
    simp only [Store.dseg_cons, List.mem_cons, not_or, List.nodup_cons] at hd hrn hnd
    obtain ⟨hhead, hprev, hd⟩ := hd
    vcgen [List.PushFront]
    all_goals go_heap_simp
    all_goals try ((repeat' split) <;> simp_all; done)
    all_goals list_ok
go_spec List.PushFront.correct

theorem List.Remove.correct : List.Remove.spec := by
  intro l n h0
  apply Heap.triple_at
  rintro ⟨⟨⟨rl, rfl, hvl⟩, hok⟩, ⟨rn, rfl, hmem⟩⟩
  simp only [without]
  obtain ⟨hd, hnd, hv, ht, hn⟩ := List.ok_elim hok
  generalize List.nodes h0 (some rl) = ns at *
  simp only [Heap.at!_some, Mem.store_List] at hd ht hn
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hmem
  rw [Store.dseg_append] at hd
  obtain ⟨m, hxs, hys⟩ := hd
  simp only [Store.dseg_cons] at hys
  obtain ⟨rfl, hprev, hys⟩ := hys
  have hnd' := hnd
  have := (h0.heapList.read rl).n.toInt_lt
  have := (h0.heapList.read rl).n.le_toInt
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, ne_eq] at hnd'
  rcases List.eq_nil_or_concat xs with rfl | ⟨xs, p, rfl⟩
  · cases ys with
    | nil =>
      simp at hxs hys hprev
      vcgen [List.Remove]
      all_goals go_heap_simp
      all_goals try ((repeat' split) <;> simp_all; done)
      all_goals list_ok
    | cons y ys =>
      simp at hxs hys hprev
      vcgen [List.Remove]
      all_goals go_heap_simp
      all_goals try ((repeat' split) <;> simp_all; done)
      all_goals list_ok
  · simp only [List.concat_eq_append] at *
    rw [Store.dseg_append] at hxs
    obtain ⟨m, hxs, hp⟩ := hxs
    simp only [Store.dseg_cons, Store.dseg_nil] at hp
    obtain ⟨rfl, hpp, hpn⟩ := hp
    simp only [List.getLast?_append, List.getLast?_singleton, ] at hprev hys
    have hrn : rn ∉ xs ∧ rn ≠ p ∧ p ∉ xs := by
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · exact hnd.2.2 rn (by simp [h]) rn (by simp) rfl
      · exact hnd.2.2 p (by simp) rn (by simp) h.symm
      · exact hnd.1.2.2 p h p (by simp) rfl
    have he : (xs ++ [p] ++ rn :: ys).erase rn = xs ++ p :: ys := by
      rw [List.erase_append_right _ (by simp [hrn.1, hrn.2]), List.erase_cons_head]; simp
    rw [he]
    cases ys with
    | nil =>
      simp at hys
      vcgen [List.Remove]
      all_goals go_heap_simp
      all_goals try ((repeat' split) <;> simp_all; done)
      all_goals list_ok
    | cons y ys =>
      simp at hys
      have hy : y ∉ xs ∧ y ≠ p ∧ y ≠ rn ∧ rn ∉ ys ∧ p ∉ ys ∧ y ∉ ys ∧ (∀ q ∈ xs, q ∉ ys) := by
        simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
          fun q hq h => ?_⟩
        · exact hnd.2.2 y (by simp [h]) y (by simp) rfl
        · exact hnd.2.2 p (by simp) y (by simp) h.symm
        · exact hnd.2.1.1 (by simp [h])
        · exact hnd.2.1.1 (by simp [h])
        · exact hnd.2.2 p (by simp) p (by simp [h]) rfl
        · exact hnd.2.1.2.1 h
        · exact hnd.2.2 q (by simp [hq]) q (by simp [h]) rfl
      have hnd2 : (xs ++ p :: y :: ys).Nodup :=
        List.Nodup.sublist (by simp) hnd
      have hv2 : h0.heapNode.allValid (xs ++ p :: y :: ys) := fun q hq =>
        hv q (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          rcases hq with h | h | h | h <;> simp [h])
      clear hmem hnd' hok hnd hv
      vcgen [List.Remove]
      all_goals go_heap_simp
      all_goals try ((repeat' split) <;> simp_all; done)
      all_goals list_ok

go_spec List.Remove.correct

/-- One step of a walk along a list: `Store.reach_step`, in the form that the
verification conditions of `Keys` need. -/
theorem List.walk_step (s : Store Node) (hd : Option (Ref Node)) (ns : _root_.List (Ref Node))
    (hds : s.dseg Node.next Node.prev hd none ns none) (hnd : ns.Nodup) (hv : s.allValid ns)
    (k : Nat) (r : Ref Node) (hp : s.reach Node.next (some r) = ns.drop k) :
    k < ns.length ∧ ns[k]? = some r ∧
      s.reach Node.next (s.read r).next = ns.drop (k + 1) ∧
      s.length Node.next (some r) = s.length Node.next (s.read r).next + 1 := by
  have e := Store.reach_step s Node.next Node.prev hd ns hds hnd hv k r hp
  have hk : k < ns.length := by
    have := congrArg _root_.List.length e; simp at this; omega
  refine ⟨hk, ?_, ?_, ?_⟩
  · have := congrArg (·[0]?) e; simpa [List.getElem?_drop] using this
  · rw [← List.drop_drop, e]; simp
  · simp only [Store.length, hp, e]; simp

theorem List.Keys.correct : List.Keys.spec := by
  intro l h0
  apply Heap.triple_at
  rintro ⟨⟨rl, rfl, -⟩, hok⟩
  obtain ⟨hd, hnd, hv, ht, hn⟩ := List.ok_elim hok
  have := (h0.heapList.read rl).n.toInt_lt
  simp only [Heap.at!_some, Mem.store_List] at hd ht hn
  have h63 : (List.nodes h0 (some rl)).length < 2 ^ 63 := by omega
  clear this
  vcgen [List.Keys]
  all_goals go_mem
  all_goals go_heap_simp [List.walked, List.keysAre]
  case vc1 => simp [Store.length, List.nodes]
  case vc7 =>
    obtain ⟨hk, -⟩ := List.walk_step _ _ _ hd hnd hv _ _ (by assumption)
    simp only [Slice.size] at *
    omega
  case vc8 =>
    obtain ⟨hk, hr, hnext, hlen⟩ := List.walk_step _ _ _ hd hnd hv _ _ (by assumption)
    simp only [Slice.size] at *
    refine ⟨by omega, by omega, hnext, fun i hi => ?_⟩
    have e := ‹∀ (k : Nat), _ = if k = _ then _ else _› i
    rw [getElem!_pos _ i (by omega)] at e
    rw [e]
    split
    · subst_vars
      rw [List.getElem?_eq_getElem hk] at hr ⊢
      simp only [Option.some.injEq] at hr
      simp [hr]
    · rw [getElem!_pos _ i (by omega)]
      have hi' : i < _ := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) ‹_›
      simp_all

go_spec List.Keys.correct

/-! ## Lemmas about the entries of a cache

These are pure: lists of nodes and their keys, with no heap. -/

/-- The value of a key in a list of entries: `LRU.lookup` without the heap. -/
def lookupL (es : _root_.List (Int64 × Int64)) (k : Int64) : Option Int64 :=
  (es.filter (·.1 = k)).head?.map (·.2)

theorem LRU.lookup_eq (h : Mem) (c : Option (Ref LRU)) (k : Int64) :
    LRU.lookup h c k = lookupL (LRU.entries h c) k := rfl

/-- A key and a value of a node. -/
abbrev kv (h : Mem) (r : Ref Node) : Int64 × Int64 :=
  ((h.heapNode.read r).Key, (h.heapNode.read r).Val)

theorem LRU.entries_eq {h : Mem} {rc : Ref LRU} {rl : Ref List}
    (hrl : (h.heapLRU.read rc).order = some rl) :
    LRU.entries h (some rc) = (List.nodes h (some rl)).map (kv h) := by
  simp [LRU.entries, Heap.at!, hrl]

theorem LRU.lookup_none (h : Mem) (ns : _root_.List (Ref Node)) (k : Int64)
    (hk : ∀ q ∈ ns, (h.heapNode.read q).Key ≠ k) : lookupL (ns.map (kv h)) k = none := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hk
    have := ih hk.2
    simp only [lookupL, List.map_cons] at this ⊢
    rw [List.filter_cons_of_neg (by simpa [kv] using hk.1)]
    exact this

theorem LRU.lookup_some (h : Mem) (ns : _root_.List (Ref Node)) (a : Ref Node) (ha : a ∈ ns)
    (hu : ∀ q ∈ ns, (h.heapNode.read q).Key = (h.heapNode.read a).Key → q = a) :
    lookupL (ns.map (kv h)) (h.heapNode.read a).Key = some (h.heapNode.read a).Val := by
  induction ns with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at ha hu
    simp only [lookupL, List.map_cons] at ih ⊢
    by_cases e : (h.heapNode.read x).Key = (h.heapNode.read a).Key
    · rw [List.filter_cons_of_pos (by simpa [kv] using e), hu.1 e]
      rfl
    · rcases ha with rfl | ha
      · exact absurd rfl e
      · rw [List.filter_cons_of_neg (by simpa [kv] using e)]
        exact ih ha hu.2

theorem LRU.map_erase (f : Ref Node → Int64 × Int64) (ns : _root_.List (Ref Node)) (a : Ref Node)
    (hnd : ns.Nodup) (hu : ∀ q ∈ ns, (f q).1 = (f a).1 → q = a) :
    (ns.erase a).map f = (ns.map f).filter (·.1 ≠ (f a).1) := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hu hnd
    by_cases e : x = a
    · subst e
      simp only [List.erase_cons_head, List.map_cons, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ite_false]
      symm; rw [List.filter_eq_self]
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have : (f q).1 ≠ (f x).1 := fun h => hnd.1 (hu.2 q hq h ▸ hq)
      simpa using this
    · have : (f x).1 ≠ (f a).1 := fun h => e (hu.1 h)
      rw [List.erase_cons_tail (by simpa using e)]
      simp [this, ih hnd.2 hu.2]

/-- Moving a node of a cache to the front of its list keeps the cache a
cache, and moves its entry to the front. `Get` does it, and `Put` of a key
that is there does it after it writes the value. -/
theorem LRU.ok_moveFront {h0 h : Mem} {rc : Ref LRU} {rl : Ref List} {rn : Ref Node}
    (hok0 : LRU.ok h0 (some rc)) (hrl : (h0.heapLRU.read rc).order = some rl)
    (hmem : rn ∈ List.nodes h0 (some rl))
    (hhas : List.has h (some rl) (rn :: (List.nodes h0 (some rl)).erase rn))
    (hL : h.heapLRU = h0.heapLRU) (hLn : h.heapList.next = h0.heapList.next)
    (hkey : ∀ r, (h.heapNode.read r).Key = (h0.heapNode.read r).Key)
    (hval : ∀ r, r ≠ rn → (h.heapNode.read r).Val = (h0.heapNode.read r).Val) :
    LRU.ok h (some rc) ∧
      LRU.entries h (some rc) = kv h rn :: (LRU.entries h0 (some rc)).filter (·.1 ≠ (h.heapNode.read rn).Key) ∧
      lookupL (LRU.entries h0 (some rc)) (h0.heapNode.read rn).Key = some (h0.heapNode.read rn).Val := by
  obtain ⟨⟨_, e, hvc⟩, ⟨_, e', hvl⟩, hok, hlive, hsize, hitems, hnone, hnodes, hcap, hlen⟩ := hok0
  cases e
  simp only [Heap.at!_some, Mem.store_LRU, hrl, Option.some.injEq] at e' hok hlive hsize hitems hnone hnodes hcap hlen
  subst e'
  obtain ⟨hokl, hns⟩ := hhas
  obtain ⟨-, hnd, -, -, -⟩ := List.ok_elim hok
  have hp := List.perm_cons_erase hmem
  have hu : ∀ q ∈ List.nodes h0 (some rl), (h0.heapNode.read q).Key = (h0.heapNode.read rn).Key → q = rn := by
    intro q hq e
    have h1 := hnodes q hq
    have h2 := hnodes rn hmem
    rw [e, h2] at h1
    simpa using h1.symm
  have hrl' : (h.heapLRU.read rc).order = some rl := by rw [hL]; exact hrl
  have hrn : rn ∉ (List.nodes h0 (some rl)).erase rn := hnd.not_mem_erase
  refine ⟨⟨⟨rc, rfl, by rw [hL]; exact hvc⟩, ⟨rl, by simp [Heap.at!, hrl'], by
      simp only [Store.valid, hLn] at hvl ⊢; exact hvl⟩, ?_⟩, ?_, ?_⟩
  · simp only [Heap.at!_some, Mem.store_LRU, hL, hrl, hns]
    refine ⟨hokl, hlive, by rw [hsize, ← hp.length_eq], fun k r hk => ?_, hnone, fun r hr => ?_,
      hcap, by rw [← hp.length_eq]; exact hlen⟩
    · obtain ⟨h1, h2⟩ := hitems k r hk
      exact ⟨hp.mem_iff.mp h1, by rw [hkey]; exact h2⟩
    · rw [hkey]; exact hnodes r (hp.mem_iff.mpr hr)
  · rw [LRU.entries_eq hrl', LRU.entries_eq hrl, hns, List.map_cons, hkey]
    congr 1
    have : ∀ q ∈ (List.nodes h0 (some rl)).erase rn, kv h q = kv h0 q := by
      intro q hq
      have : q ≠ rn := fun e => hrn (e ▸ hq)
      simp [kv, hkey, hval q this]
    rw [List.map_congr_left this]
    exact LRU.map_erase (kv h0) _ rn hnd hu
  · rw [LRU.entries_eq hrl]
    exact LRU.lookup_some _ _ _ hmem hu


/-! ## Frame lemmas for a list

A write to a cache, a write of the value of a node, and a `new` node leave
a list alone. -/

@[simp] theorem List.nodes_setLRU (h : Mem) (s : Store LRU) (l : Option (Ref List)) :
    List.nodes { h with heapLRU := s } l = List.nodes h l := rfl

@[simp] theorem List.ok_setLRU (h : Mem) (s : Store LRU) (l : Option (Ref List)) :
    List.ok { h with heapLRU := s } l ↔ List.ok h l := Iff.rfl

theorem List.has_write_links {h : Mem} {l : Option (Ref List)} (r : Ref Node) (v : Node)
    (hok : List.ok h l) (hn : v.next = (h.heapNode.read r).next) (hp : v.prev = (h.heapNode.read r).prev) :
    List.has { h with heapNode := h.heapNode.write r v } l (List.nodes h l) := by
  obtain ⟨hd, hnd, hv, ht, hn'⟩ := List.ok_elim hok
  refine List.ok_intro _ ?_ hnd ?_ ht hn'
  · exact (Store.dseg_write_links _ _ _ _ _ _ _ _ _ hn hp).mpr hd
  · intro q hq; simpa [Store.valid] using hv q hq

theorem List.has_alloc {h : Mem} {l : Option (Ref List)} (v : Node) (hok : List.ok h l) :
    List.has { h with heapNode := (h.heapNode.alloc v).2 } l (List.nodes h l) := by
  obtain ⟨hd, hnd, hv, ht, hn'⟩ := List.ok_elim hok
  refine List.ok_intro _ ?_ hnd ?_ ht hn'
  · exact (Store.dseg_alloc _ _ _ _ _ _ _ _ hv).mpr hd
  · intro q hq; exact Store.valid_alloc _ _ _ (hv q hq)

/-! ## Lemmas for `Put` of a new key

`Put` of a key that is not there may evict the last node, and then adds a
new node at the front. The heap between the two steps is not one `Mem` in
the verification conditions, but its three stores; so these lemmas take
the stores `N`, `L` and `C`. -/

theorem LRU.nodup_keys {h : Mem} {rc : Ref LRU} (hok : LRU.ok h (some rc)) {rl : Ref List}
    (hrl : (h.heapLRU.read rc).order = some rl) :
    ∀ q ∈ List.nodes h (some rl), ∀ q' ∈ List.nodes h (some rl),
      (h.heapNode.read q).Key = (h.heapNode.read q').Key → q = q' := by
  obtain ⟨-, -, -, -, -, -, -, hnodes, -, -⟩ := hok
  simp only [Heap.at!_some, Mem.store_LRU, hrl] at hnodes
  intro q hq q' hq' e
  have h1 := hnodes q hq
  rw [e, hnodes q' hq'] at h1
  simpa using h1.symm

theorem LRU.key_absent {h : Mem} {rc : Ref LRU} (hok : LRU.ok h (some rc)) {rl : Ref List}
    (hrl : (h.heapLRU.read rc).order = some rl) {k : Int64}
    (hk : (h.heapLRU.read rc).items.get? k = none) :
    ∀ q ∈ List.nodes h (some rl), (h.heapNode.read q).Key ≠ k := by
  obtain ⟨-, -, -, -, -, -, -, hnodes, -, -⟩ := hok
  simp only [Heap.at!_some, Mem.store_LRU, hrl] at hnodes
  intro q hq e
  have := hnodes q hq
  rw [e, hk] at this
  cases this

theorem LRU.filter_absent {h : Mem} {rc : Ref LRU} (hok : LRU.ok h (some rc)) {rl : Ref List}
    (hrl : (h.heapLRU.read rc).order = some rl) {k : Int64}
    (hk : (h.heapLRU.read rc).items.get? k = none) :
    (LRU.entries h (some rc)).filter (fun x => decide ¬x.fst = k) = LRU.entries h (some rc) := by
  rw [List.filter_eq_self, LRU.entries_eq hrl]
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  simpa [kv] using LRU.key_absent hok hrl hk q hq

theorem List.erase_getLast {ns : _root_.List (Ref Node)} {a : Ref Node} (hnd : ns.Nodup)
    (ha : ns.getLast? = some a) : ns.erase a = ns.dropLast := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  have : a ∉ ys := by
    intro h
    simp only [List.nodup_append, List.nodup_cons] at hnd
    exact hnd.2.2 a h a (by simp) rfl
  rw [List.erase_append_right _ this]
  simp

/-- The nodes of a list after a `new` node, with any cache store. -/
theorem List.nodes_alloc {W : World} {N : Store Node} {L : Store List} {C C' : Store LRU} {l : Option (Ref List)}
    (nv : Node) (hok : List.ok ⟨W, N, L, C⟩ l) :
    List.has ⟨W, (N.alloc nv).snd, L, C'⟩ l (List.nodes ⟨W, N, L, C⟩ l) :=
  List.has_alloc (h := ⟨W, N, L, C⟩) nv hok

/-- The precondition of `PushFront` for the new node. -/
theorem LRU.insertNew_pre {W : World} {N : Store Node} {L : Store List} {C : Store LRU} {rc : Ref LRU}
    {rl : Ref List} {k v : Int64} (a : GoMap Int64 (Option (Ref Node)))
    (hok : LRU.ok ⟨W, N, L, C⟩ (some rc)) (hrl : (C.read rc).order = some rl)
    (hlt : ((List.nodes ⟨W, N, L, C⟩ (some rl)).length : Int) < (C.read rc).cap.toInt) :
    ∃ rl' rn, ((C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order }).read rc).order =
        some rl' ∧ some (N.alloc { Key := k, Val := v }).fst = some rn ∧
      List.ok ⟨W, (N.alloc { Key := k, Val := v }).snd, L,
        C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order }⟩ (some rl') ∧
      L.valid rl' ∧ (N.alloc { Key := k, Val := v }).snd.valid rn ∧
      rn ∉ List.nodes ⟨W, (N.alloc { Key := k, Val := v }).snd, L,
        C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order }⟩ (some rl') ∧
      (List.nodes ⟨W, (N.alloc { Key := k, Val := v }).snd, L,
        C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order }⟩ (some rl')).length + 1 <
        2 ^ 63 := by
  obtain ⟨-, ⟨_, e, hvl⟩, hokl, -⟩ := hok
  simp only [Heap.at!_some, Mem.store_LRU, hrl, Option.some.injEq] at e hokl
  subst e
  have hw := List.nodes_alloc (C' := C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order })
    { Key := k, Val := v } hokl
  obtain ⟨-, -, hv, -, -⟩ := List.ok_elim hokl
  refine ⟨rl, _, by simp [hrl], rfl, hw.1, hvl, Store.valid_alloc_new _ _, ?_, ?_⟩
  · rw [hw.2]; intro hm
    exact Store.alloc_fresh _ { Key := k, Val := v } _ (hv _ hm) rfl
  · rw [hw.2]; have := (C.read rc).cap.toInt_lt; omega

/-- The cache after `PushFront` of the new node. -/
theorem LRU.insertNew_post {W : World} {N : Store Node} {L : Store List} {C : Store LRU} {rc : Ref LRU}
    {rl : Ref List} {k v : Int64} {a : GoMap Int64 (Option (Ref Node))} {hf : Mem}
    (hok : LRU.ok ⟨W, N, L, C⟩ (some rc)) (hrl : (C.read rc).order = some rl)
    (hlt : ((List.nodes ⟨W, N, L, C⟩ (some rl)).length : Int) < (C.read rc).cap.toInt)
    (hk : (C.read rc).items.get? k = none)
    (ha : a.live = true ∧ (∀ j, a.get? j =
      if j = k then some (some (N.alloc { Key := k, Val := v }).fst) else (C.read rc).items.get? j))
    (hsz : a.size = (C.read rc).items.size + 1)
    (hhas : List.has hf (some rl) ((N.alloc { Key := k, Val := v }).fst :: List.nodes ⟨W, N, L, C⟩ (some rl)))
    (hL : hf.heapLRU = C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order })
    (hLn : hf.heapList.next = L.next)
    (hkv : ∀ r, (hf.heapNode.read r).Key = ((N.alloc { Key := k, Val := v }).snd.read r).Key ∧
      (hf.heapNode.read r).Val = ((N.alloc { Key := k, Val := v }).snd.read r).Val) :
    LRU.ok hf (some rc) ∧ (hf.heapLRU.read rc).cap = (C.read rc).cap ∧
      LRU.entries hf (some rc) = (k, v) :: LRU.entries ⟨W, N, L, C⟩ (some rc) := by
  have habs := LRU.key_absent (h := ⟨W, N, L, C⟩) hok hrl hk
  have hent := LRU.entries_eq (h := ⟨W, N, L, C⟩) hrl
  obtain ⟨⟨_, e0, hvc⟩, ⟨_, e, hvl⟩, hokl, hlive, hsize, hitems, hnone, hnodes, hcap, hlen⟩ := hok
  cases e0
  simp only [Heap.at!_some, Mem.store_LRU, hrl, Option.some.injEq] at e hokl hvl hlive hsize hitems hnone hnodes hcap hlen
  subst e
  obtain ⟨-, hnd, hv, -, -⟩ := List.ok_elim hokl
  obtain ⟨ha1, ha2⟩ := ha
  have hc : hf.heapLRU.read rc = { cap := (C.read rc).cap, items := a, order := (C.read rc).order } := by
    simp [hL]
  have hrl' : (hf.heapLRU.read rc).order = some rl := by simp [hc, hrl]
  have hold : ∀ q ∈ List.nodes ⟨W, N, L, C⟩ (some rl), (hf.heapNode.read q).Key = (N.read q).Key ∧
      (hf.heapNode.read q).Val = (N.read q).Val := by
    intro q hq
    rw [(hkv q).1, (hkv q).2, Store.read_alloc_valid _ _ _ (hv q hq)]
    exact ⟨rfl, rfl⟩
  have hnew : (hf.heapNode.read (N.alloc { Key := k, Val := v }).fst).Key = k ∧
      (hf.heapNode.read (N.alloc { Key := k, Val := v }).fst).Val = v := by
    simp [hkv]
  have hfresh : (N.alloc { Key := k, Val := v }).fst ∉ List.nodes ⟨W, N, L, C⟩ (some rl) := fun hm =>
    Store.alloc_fresh _ { Key := k, Val := v } _ (hv _ hm) rfl
  refine ⟨⟨⟨rc, rfl, by rw [hL]; exact hvc⟩, ⟨rl, by simp [Heap.at!, hrl'], by
      simpa [Store.valid, hLn] using hvl⟩, ?_⟩, by simp [hc], ?_⟩
  · simp only [Heap.at!_some, Mem.store_LRU, hc, hrl, hhas.2]
    refine ⟨hhas.1, ha1, by rw [hsz, hsize]; simp, fun k' r hk' => ?_, fun k' => ?_, fun r hr => ?_,
      hcap, ?_⟩
    · rw [ha2] at hk'
      split at hk'
      · subst_vars
        simp only [Option.some.injEq] at hk'
        subst hk'
        exact ⟨List.mem_cons_self, hnew.1⟩
      · obtain ⟨h1, h2⟩ := hitems k' r hk'
        exact ⟨List.mem_cons_of_mem _ h1, by rw [(hold r h1).1]; exact h2⟩
    · rw [ha2]; split
      · simp
      · exact hnone k'
    · rw [ha2]
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hnew.1]; simp
      · simp only [(hold r hr).1, habs r hr, ite_false]
        exact hnodes r hr
    · simp only [List.length_cons]; push_cast; omega
  · rw [LRU.entries_eq hrl', hhas.2, List.map_cons, hent]
    congr 1
    · simp only [kv]; rw [hnew.1, hnew.2]
    · apply List.map_congr_left
      intro q hq
      simp [kv, (hold q hq).1, (hold q hq).2]

/-- The cache after the eviction of its last node: the stores after
`Remove` of the tail, with the key of the tail erased from the map. -/
theorem LRU.evict {h0 h1 : Mem} {rc : Ref LRU} {rl : Ref List} {rt : Ref Node} {k : Int64}
    (hok0 : LRU.ok h0 (some rc)) (hrl : (h0.heapLRU.read rc).order = some rl)
    (hfull : (h0.heapList.read rl).n = (h0.heapLRU.read rc).cap)
    (htail : (h0.heapList.read rl).tail = some rt)
    (hk : (h0.heapLRU.read rc).items.get? k = none)
    (hhas : List.has h1 (some rl) ((List.nodes h0 (some rl)).erase rt))
    (hL : h1.heapLRU = h0.heapLRU) (hLn : h1.heapList.next = h0.heapList.next)
    (hkv : ∀ r, (h1.heapNode.read r).Key = (h0.heapNode.read r).Key ∧
      (h1.heapNode.read r).Val = (h0.heapNode.read r).Val) :
    LRU.ok ⟨h1.world, h1.heapNode, h1.heapList, h1.heapLRU.write rc
        { cap := (h1.heapLRU.read rc).cap,
          items := (h1.heapLRU.read rc).items.erase (h1.heapNode.read rt).Key,
          order := (h1.heapLRU.read rc).order }⟩ (some rc) ∧
    ((h1.heapLRU.write rc
        { cap := (h1.heapLRU.read rc).cap,
          items := (h1.heapLRU.read rc).items.erase (h1.heapNode.read rt).Key,
          order := (h1.heapLRU.read rc).order }).read rc).order = some rl ∧
    ((List.nodes ⟨h1.world, h1.heapNode, h1.heapList, h1.heapLRU.write rc
        { cap := (h1.heapLRU.read rc).cap,
          items := (h1.heapLRU.read rc).items.erase (h1.heapNode.read rt).Key,
          order := (h1.heapLRU.read rc).order }⟩ (some rl)).length : Int) <
      ((h1.heapLRU.write rc
        { cap := (h1.heapLRU.read rc).cap,
          items := (h1.heapLRU.read rc).items.erase (h1.heapNode.read rt).Key,
          order := (h1.heapLRU.read rc).order }).read rc).cap.toInt ∧
    ((h1.heapLRU.write rc
        { cap := (h1.heapLRU.read rc).cap,
          items := (h1.heapLRU.read rc).items.erase (h1.heapNode.read rt).Key,
          order := (h1.heapLRU.read rc).order }).read rc).items.get? k = none ∧
    ((h1.heapLRU.write rc
        { cap := (h1.heapLRU.read rc).cap,
          items := (h1.heapLRU.read rc).items.erase (h1.heapNode.read rt).Key,
          order := (h1.heapLRU.read rc).order }).read rc).cap = (h0.heapLRU.read rc).cap ∧
    LRU.entries ⟨h1.world, h1.heapNode, h1.heapList, h1.heapLRU.write rc
        { cap := (h1.heapLRU.read rc).cap,
          items := (h1.heapLRU.read rc).items.erase (h1.heapNode.read rt).Key,
          order := (h1.heapLRU.read rc).order }⟩ (some rc) = (LRU.entries h0 (some rc)).dropLast := by
  have hu := LRU.nodup_keys hok0 hrl
  have hent := LRU.entries_eq hrl
  obtain ⟨⟨_, e0, hvc⟩, ⟨_, e, hvl⟩, hokl, hlive, hsize, hitems, hnone, hnodes, hcap, hlen⟩ := hok0
  cases e0
  simp only [Heap.at!_some, Mem.store_LRU, hrl, Option.some.injEq] at e hokl hvl hlive hsize hitems hnone hnodes hcap hlen
  subst e
  obtain ⟨-, hnd, -, ht, hn⟩ := List.ok_elim hokl
  simp only [Heap.at!_some, Mem.store_List] at ht hn
  rw [htail] at ht
  have hrt : rt ∈ List.nodes h0 (some rl) := List.mem_of_getLast? ht.symm
  have hns := List.erase_getLast hnd ht.symm
  rw [hns] at hhas
  have hlenc : ((List.nodes h0 (some rl)).length : Int) = (h0.heapLRU.read rc).cap.toInt := by
    rw [← hn, hfull]
  have hkt : (h1.heapNode.read rt).Key = (h0.heapNode.read rt).Key := (hkv rt).1
  have hdl : ∀ q ∈ (List.nodes h0 (some rl)).dropLast, q ≠ rt := by
    intro q hq e; subst e
    rw [← hns] at hq
    exact hnd.not_mem_erase hq
  have hmem : ∀ q, q ∈ (List.nodes h0 (some rl)).dropLast ↔ q ∈ List.nodes h0 (some rl) ∧ q ≠ rt := by
    intro q
    rw [← hns]
    exact hnd.mem_erase_iff.trans (and_comm)
  simp only [hL, hkt]
  have hlen1 : (List.nodes h0 (some rl)).dropLast.length + 1 = (List.nodes h0 (some rl)).length := by
    rw [List.length_dropLast]
    have := List.length_pos_of_mem hrt
    omega
  refine ⟨⟨⟨rc, rfl, hvc⟩, ⟨rl, by simp [Heap.at!, hrl], by simpa [Store.valid, hLn] using hvl⟩, ?_⟩,
    by simp [hrl], ?_, ?_, by simp, ?_⟩
  · simp only [Heap.at!_some, Mem.store_LRU, Store.read_write, ite_true, hrl, List.nodes_setLRU, hhas.2]
    refine ⟨hhas.1, by simpa using hlive, ?_, fun k' r hk' => ?_, fun k' => ?_, fun r hr => ?_, hcap, ?_⟩
    · rw [GoMap.size_erase, hsize]
      split
      · omega
      · rename_i hh; simp [GoMap.has_eq, hnodes rt hrt] at hh
    · rw [GoMap.get?_erase] at hk'
      split at hk'
      · cases hk'
      · rename_i hne
        obtain ⟨hm1, hm2⟩ := hitems k' r hk'
        have : r ≠ rt := by intro e; subst e; exact hne hm2.symm
        exact ⟨(hmem r).mpr ⟨hm1, this⟩, by rw [(hkv r).1]; exact hm2⟩
    · rw [GoMap.get?_erase]; split
      · simp
      · exact hnone k'
    · obtain ⟨hr1, hr2⟩ := (hmem r).mp hr
      rw [GoMap.get?_erase, (hkv r).1]
      split
      · rename_i e; exact absurd (hu r hr1 rt hrt e) hr2
      · exact hnodes r hr1
    · omega
  · simp only [Store.read_write, ite_true, List.nodes_setLRU, hhas.2]; omega
  · simp only [Store.read_write, ite_true, GoMap.get?_erase]; split
    · rfl
    · exact hk
  · rw [LRU.entries_eq (h := ⟨h1.world, h1.heapNode, h1.heapList, _⟩) (rl := rl) (by simp [hrl]), List.nodes_setLRU, hhas.2, hent,
      List.map_dropLast]
    congr 1
    apply List.map_congr_left
    intro q _
    simp [kv, (hkv q).1, (hkv q).2]

theorem List.take_length_cons {α : Type} (a : α) (e : _root_.List α) (he : e ≠ []) :
    (a :: e).take e.length = a :: e.dropLast := by
  obtain ⟨ys, y, rfl⟩ := (List.eq_nil_or_concat e).resolve_left he
  simp


/-- The precondition of `PushFront` for the new node, in the form of the
verification conditions. -/
theorem LRU.insertNew_pre2 {W : World} {N : Store Node} {L : Store List} {C : Store LRU} {rc : Ref LRU}
    {rl : Ref List} {k v : Int64} (a : GoMap Int64 (Option (Ref Node)))
    (hok : LRU.ok ⟨W, N, L, C⟩ (some rc)) (hrl : (C.read rc).order = some rl)
    (hlt : ((List.nodes ⟨W, N, L, C⟩ (some rl)).length : Int) < (C.read rc).cap.toInt) :
    let C' := C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order }
    let M : Mem := ⟨W, (N.alloc { Key := k, Val := v }).snd, L, C'⟩
    List.valid M (C'.read rc).order ∧ Node.valid M (some (N.alloc { Key := k, Val := v }).fst) ∧
      List.ok M (C'.read rc).order ∧
      ¬ List.contains M (C'.read rc).order (some (N.alloc { Key := k, Val := v }).fst) ∧
      ((List.nodes M (C'.read rc).order).length : Int) < 9223372036854775807 := by
  obtain ⟨rl', rn, e1, e2, hokp, hvlp, hvn, hnin, hlen⟩ := LRU.insertNew_pre (k := k) (v := v) a hok hrl hlt
  simp only [Option.some.injEq] at e2
  subst e2
  refine ⟨⟨rl', e1, hvlp⟩, ⟨_, rfl, hvn⟩, by rw [e1]; exact hokp, ?_, ?_⟩
  · rw [e1]; rintro ⟨r, e, hm⟩
    simp only [Option.some.injEq] at e
    subst e
    exact hnin hm
  · rw [e1]
    have : (List.nodes ⟨W, (N.alloc { Key := k, Val := v }).snd, L,
        C.write rc { cap := (C.read rc).cap, items := a, order := (C.read rc).order }⟩ (some rl')).length <
        9223372036854775807 := by omega
    exact Int.ofNat_lt.mpr this

theorem NewList.correct : NewList.spec := by
  intro h0
  apply Heap.triple_at
  intro _
  vcgen [NewList]
  all_goals go_mem
  case vc1 => exact ⟨_, rfl, Store.valid_alloc_new _ _⟩
  case vc2 =>
    refine List.ok_intro [] ?_ List.nodup_nil (fun _ h => by simp at h) ?_ ?_ <;> simp [Heap.at!]
  all_goals rfl
go_spec NewList.correct

theorem NewLRU.correct : NewLRU.spec := by
  intro capacity h0
  apply Heap.triple_at
  intro hcap
  vcgen [NewLRU]
  all_goals go_mem
  all_goals obtain ⟨⟨⟨rl, rfl, hvl⟩, hhas⟩, hw, hN, -⟩ := hNewList
  case vc1 =>
    simp only [LRU.ok, Heap.at!_some, Mem.store_LRU, Store.alloc_fst, Store.read_alloc, ite_true,
      List.ok_setLRU, List.nodes_setLRU, hhas.2]
    refine ⟨⟨_, rfl, Store.valid_alloc_new _ _⟩, ⟨rl, rfl, hvl⟩, hhas.1, by simp, by simp, by simp, by simp,
      by simp, hcap, by simp; omega⟩
  case vc2 => simp [Heap.at!]
  case vc3 => simp [LRU.isEmpty, LRU.entries, Heap.at!, hhas.2]
  case vc4 => exact hw
  case vc5 => exact hN
go_spec NewLRU.correct

theorem LRU.Len.correct : LRU.Len.spec := by
  intro c h0
  apply Heap.triple_at
  intro hok
  vcgen [LRU.Len]
  all_goals go_mem
  case vc1 =>
    obtain ⟨-, -, hokl, -⟩ := hok
    simp only [Heap.at!_some, Mem.store_LRU, hsome] at hokl
    obtain ⟨-, -, hn⟩ := hokl
    simp only [LRU.size, LRU.entries, Heap.at!_some, Mem.store_LRU, Mem.store_List, hsome,
      List.length_map] at hn ⊢
    exact hn
  case vc6 =>
    obtain ⟨-, ⟨_, e, -⟩, -⟩ := hok
    simp [Heap.at!, ‹_ = none›] at e
  case vc7 =>
    obtain ⟨⟨_, e, -⟩, -⟩ := hok
    cases e
go_spec LRU.Len.correct

theorem LRU.Get.correct : LRU.Get.spec := by
  intro c k h0
  apply Heap.triple_at
  intro hok0
  obtain ⟨⟨rc, rfl, hvc⟩, ⟨rl, hrl, hvl⟩, hok, hlive, hsize, hitems, hnone, hnodes, hcap, hlen⟩ := id hok0
  simp only [Heap.at!_some, Mem.store_LRU] at hrl hok hitems hnone hnodes
  rw [hrl] at hok hitems hnodes
  simp only [LRU.got, LRU.lookup_eq]
  cases hk : (h0.heapLRU.read rc).items.get? k with
  | none =>
    have hl : lookupL (LRU.entries h0 (some rc)) k = none := by
      rw [LRU.entries_eq hrl]
      refine LRU.lookup_none _ _ _ fun q hq e => ?_
      have := hnodes q hq
      rw [e, hk] at this
      cases this
    vcgen [LRU.Get]
    all_goals go_mem
    all_goals try (simp [GoMap.has_eq, hk] at hif; done)
    all_goals first | exact hok0 | exact hl | rfl
  | some p =>
    have hp := hnone k
    rw [hk] at hp
    obtain ⟨rn, rfl⟩ : ∃ rn, p = some rn := by
      cases p with
      | none => exact absurd rfl hp
      | some rn => exact ⟨rn, rfl⟩
    obtain ⟨hmem, rfl⟩ := hitems k rn hk
    have hfind : (h0.heapLRU.read rc).items.find (h0.heapNode.read rn).Key = some rn := by
      simp [GoMap.find_eq, hk]
    have hhas : (h0.heapLRU.read rc).items.has (h0.heapNode.read rn).Key = true := by
      simp [GoMap.has_eq, hk]
    obtain ⟨-, hnd, hv, -, hn⟩ := List.ok_elim hok
    have := (h0.heapList.read rl).n.toInt_lt
    simp only [Heap.at!_some, Mem.store_List] at hn
    have h63 : (List.nodes h0 (some rl)).length < 2 ^ 63 := by omega
    clear this
    vcgen [LRU.Get]
    all_goals go_mem
    all_goals try simp only [hrl, hfind]
    case vc13 => exact ⟨rl, rfl, hvl⟩
    case vc14 => exact hok
    case vc15 => exact ⟨rn, rfl, hmem⟩
    all_goals
      obtain ⟨⟨hok1, hns1⟩, hw1, hNn1, hkv1, hLn1, hL1⟩ := hRemove
      simp only [hL1, hrl, hfind, without] at hok1 hns1 ⊢
    case vc16 => exact ⟨rl, rfl, by simpa [Store.valid, hLn1] using hvl⟩
    case vc17 => exact ⟨rn, rfl, by simpa [Store.valid, hNn1] using hv rn hmem⟩
    case vc18 => exact hok1
    case vc19 => simpa [List.contains, hns1] using hnd.not_mem_erase
    case vc20 =>
      rw [hns1, List.length_erase_of_mem hmem]
      have : (List.nodes h0 (some rl)).length - 1 < 9223372036854775807 := by omega
      exact Int.ofNat_lt.mpr this
    all_goals
      obtain ⟨⟨hok2, hns2⟩, hw2, hNn2, hkv2, hLn2, hL2⟩ := hPushFront
      simp only [hL1, hrl, hns1, hfind, cons, Option.toList_some, List.singleton_append] at hok2 hns2
      have hkey : ∀ r, (h2.heapNode.read r).Key = (h0.heapNode.read r).Key :=
        fun r => (hkv2 r).1.trans (hkv1 r).1
      have hval : ∀ r, (h2.heapNode.read r).Val = (h0.heapNode.read r).Val :=
        fun r => (hkv2 r).2.trans (hkv1 r).2
      obtain ⟨hokh, he, hl⟩ := LRU.ok_moveFront hok0 hrl hmem ⟨hok2, hns2⟩ (hL2.trans hL1)
        (hLn2.trans hLn1) hkey (fun r _ => hval r)
    case vc21 => exact hokh
    case vc22 => simp [Heap.at!, hL2, hL1]
    case vc26 => simpa [hval] using hl
    case vc27 => rw [he]; simp [kv, hkey, hval]
    case vc28 => rw [hw2, hw1]
    case vc29 => rw [hNn2, hNn1]
    case vc30 => exact hkey _
    case vc31 => exact hval _
    case vc32 => rw [hLn2, hLn1]
    case vc33 => rw [hL2, hL1]
go_spec LRU.Get.correct

theorem LRU.Put.correct : LRU.Put.spec := by
  intro c k v h0
  apply Heap.triple_at
  intro hok0
  obtain ⟨⟨rc, rfl, hvc⟩, ⟨rl, hrl, hvl⟩, hok, hlive, hsize, hitems, hnone, hnodes, hcap, hlen⟩ := id hok0
  simp only [Heap.at!_some, Mem.store_LRU] at hrl hok hsize hitems hnone hnodes hcap hlen
  rw [hrl] at hok hsize hitems hnodes hlen
  obtain ⟨-, hnd, hv, ht, hn⟩ := List.ok_elim hok
  simp only [Heap.at!_some, Mem.store_List] at ht hn
  have := (h0.heapList.read rl).n.toInt_lt
  have h63 : (List.nodes h0 (some rl)).length < 2 ^ 63 := by omega
  clear this
  simp only [LRU.put]
  cases hk : (h0.heapLRU.read rc).items.get? k with
  | none =>
    have hfind : (h0.heapLRU.read rc).items.find k = none := by simp [GoMap.find_eq, hk] <;> rfl
    have hhas : (h0.heapLRU.read rc).items.has k = false := by simp [GoMap.has_eq, hk]
    by_cases hfull : (h0.heapList.read rl).n = (h0.heapLRU.read rc).cap
    · have hlc : ((List.nodes h0 (some rl)).length : Int) = (h0.heapLRU.read rc).cap.toInt := by
        rw [← hn, hfull]
      obtain ⟨rt, htail⟩ : ∃ rt, (h0.heapList.read rl).tail = some rt := by
        rw [ht]
        cases e : (List.nodes h0 (some rl)).getLast? with
        | none => simp at e; rw [e] at hlc; simp at hlc; omega
        | some rt => exact ⟨rt, rfl⟩
      have hle0 : (List.nodes h0 (some rl)).length = (h0.heapLRU.read rc).cap.toInt.toNat := by omega
      have hne0 : List.nodes h0 (some rl) ≠ [] := List.ne_nil_of_mem (List.mem_of_getLast? (ht ▸ htail))
      vcgen [LRU.Put]
      all_goals go_mem
      all_goals try (simp only [hhas, Bool.false_eq_true] at hif; done)
      case vc37 => exact absurd (htail.symm.trans ‹_ = none›) (by simp)
      all_goals try simp only [hrl, htail]
      case vc19 => exact ⟨rl, rfl, hvl⟩
      case vc20 => exact hok
      case vc21 => exact ⟨rt, rfl, List.mem_of_getLast? (ht ▸ htail)⟩
      all_goals
        obtain ⟨hhasR, hw1, hNn1, hkv1, hLn1, hL1⟩ := hRemove
        simp only [hrl, htail, without] at hhasR
        obtain ⟨hok2, hrl2, hlt2, hk2, hcap2, hent2⟩ := LRU.evict hok0 hrl hfull htail hk hhasR hL1 hLn1 hkv1
      case vc22 =>
        obtain ⟨-, -, -, hl2, -⟩ := hok2
        simpa [Heap.at!] using hl2
      case vc23 =>
        right
        have hs := hok2.2.2.2.2.1
        have := (h0.heapLRU.read rc).cap.toInt_lt
        simp only [Heap.at!_some, Mem.store_LRU, hrl2] at hs hlt2
        simp only [Store.read_write, ite_true, hL1] at hs hlt2 ⊢
        omega
      case vc24 | vc25 | vc26 | vc27 | vc28 =>
        have := LRU.insertNew_pre2 (W := h1.world) (N := h1.heapNode) (L := h1.heapList) (k := k) (v := v)
          ‹GoMap _ _› hok2 hrl2 hlt2
        first | exact this.1 | exact this.2.1 | exact this.2.2.1 | exact this.2.2.2.1 | exact this.2.2.2.2
      all_goals
        obtain ⟨ha1, ha2, -, ha4⟩ := ‹GoMap.live _ = true ∧ _›
        obtain ⟨hhasP, hw2, -, hkv2, hLn2, hL2⟩ := hPushFront
        obtain ⟨-, -, hokl1, -⟩ := id hok2
        simp only [Heap.at!_some, Mem.store_LRU, hrl2] at hokl1
        have hal := fun C' => (List.nodes_alloc (W := h1.world) (N := h1.heapNode) (L := h1.heapList)
            (C' := C') { Key := k, Val := v } hokl1).2
        simp only [Store.read_write, ite_true, hL1, hrl, hal, cons, Option.toList_some,
          List.singleton_append] at hhasP
        obtain ⟨hokf, hcapf, hef⟩ := LRU.insertNew_post (W := h1.world) (N := h1.heapNode) (L := h1.heapList)
          hok2 hrl2 hlt2 hk2 ⟨ha1, ha2⟩ (ha4 (by simp [GoMap.has_eq, hL1, hk])) hhasP hL2 hLn2 hkv2
      case vc29 => exact hokf
      case vc30 => simp [Heap.at!, hcapf, hL1]
      case vc31 =>
        have hle : (LRU.entries h0 (some rc)).length = (h0.heapLRU.read rc).cap.toInt.toNat := by
          rw [LRU.entries_eq hrl, List.length_map]; exact hle0
        have hne : LRU.entries h0 (some rc) ≠ [] := by
          rw [LRU.entries_eq hrl]; simpa using hne0
        rw [hef, hent2, LRU.filter_absent hok0 hrl hk]
        simp only [Heap.at!_some, Mem.store_LRU]
        rw [← hle, List.take_length_cons _ _ hne]
      case vc32 => rw [hw2, hw1]
      case vc33 => rw [hLn2, hLn1]
      case vc34 => rw [hL2]; simp [hL1]
      case vc35 | vc36 =>
        rw [hL2]
        simp only [Store.read_write]
        split <;> rename_i e <;> (try subst e) <;> simp [*]
    · have hlt : ((List.nodes h0 (some rl)).length : Int) < (h0.heapLRU.read rc).cap.toInt := by
        have : (h0.heapList.read rl).n.toInt ≠ (h0.heapLRU.read rc).cap.toInt :=
          fun e => hfull (Int64.toInt_inj.mp e)
        omega
      have h1 : (List.nodes h0 (some rl)).length + 1 < 2 ^ 63 := by
        have := (h0.heapLRU.read rc).cap.toInt_lt
        omega
      have hle1 : (List.nodes h0 (some rl)).length + 1 ≤ (h0.heapLRU.read rc).cap.toInt.toNat := by omega
      vcgen [LRU.Put]
      all_goals go_mem
      all_goals try (simp only [hhas] at hif; done)
      case vc39 => simpa [Heap.at!] using hlive
      case vc40 => right; rw [hsize]; exact h1
      case vc41 | vc42 | vc43 | vc44 | vc45 =>
        have := LRU.insertNew_pre2 (W := h0.world) (N := h0.heapNode) (L := h0.heapList) (k := k) (v := v)
          ‹GoMap _ _› hok0 hrl hlt
        first | exact this.1 | exact this.2.1 | exact this.2.2.1 | exact this.2.2.2.1 | exact this.2.2.2.2
      all_goals
        obtain ⟨ha1, ha2, -, ha4⟩ := ‹GoMap.live _ = true ∧ _›
        obtain ⟨hhasP, hw2, -, hkv2, hLn2, hL2⟩ := hPushFront
        have hal : ∀ C', List.nodes ⟨h0.world, (h0.heapNode.alloc { Key := k, Val := v }).snd, h0.heapList, C'⟩
            (some rl) = List.nodes h0 (some rl) := fun C' =>
          (List.nodes_alloc (W := h0.world) (N := h0.heapNode) (L := h0.heapList) (C := h0.heapLRU)
            (C' := C') { Key := k, Val := v } hok).2
        simp only [Store.read_write, ite_true, hrl, hal, cons, Option.toList_some,
          List.singleton_append] at hhasP
        obtain ⟨hokf, hcapf, hef⟩ := LRU.insertNew_post (W := h0.world) (N := h0.heapNode) (L := h0.heapList)
          hok0 hrl hlt hk ⟨ha1, ha2⟩ (ha4 hhas) hhasP hL2 hLn2 hkv2
      case vc46 => exact hokf
      case vc47 => simp [Heap.at!, hcapf]
      case vc48 =>
        rw [hef, LRU.filter_absent hok0 hrl hk, List.take_of_length_le]
        rw [List.length_cons, LRU.entries_eq hrl, List.length_map]
        exact hle1
      case vc49 => exact hw2
      case vc50 => exact hLn2
      case vc51 => rw [hL2]; rfl
      case vc52 | vc53 =>
        rw [hL2, Store.read_write]
        split <;> rename_i e <;> (try subst e) <;> rfl
  | some p =>
    have hp := hnone k
    rw [hk] at hp
    obtain ⟨rn, rfl⟩ : ∃ rn, p = some rn := by
      cases p with
      | none => exact absurd rfl hp
      | some rn => exact ⟨rn, rfl⟩
    obtain ⟨hmem, rfl⟩ := hitems k rn hk
    have hfind : (h0.heapLRU.read rc).items.find (h0.heapNode.read rn).Key = some rn := by
      simp [GoMap.find_eq, hk]
    have hhas : (h0.heapLRU.read rc).items.has (h0.heapNode.read rn).Key = true := by
      simp [GoMap.has_eq, hk]
    have hw : List.has (Mem.mk h0.world (h0.heapNode.write rn (Node.mk (h0.heapNode.read rn).Key v
          (h0.heapNode.read rn).prev (h0.heapNode.read rn).next)) h0.heapList h0.heapLRU)
        (some rl) (List.nodes h0 (some rl)) :=
      List.has_write_links _ _ hok rfl rfl
    vcgen [LRU.Put]
    all_goals go_mem
    all_goals try simp only [hrl, hfind]
    case vc1 => exact ⟨rl, rfl, hvl⟩
    case vc2 => exact hw.1
    case vc3 => exact ⟨rn, rfl, by rw [hw.2]; exact hmem⟩
    all_goals
      obtain ⟨⟨hok1, hns1⟩, hw1, hNn1, hkv1, hLn1, hL1⟩ := hRemove
      simp only [hL1, hrl, hfind, without, hw.2] at hok1 hns1 ⊢
    case vc4 => exact ⟨rl, rfl, by simpa [Store.valid, hLn1] using hvl⟩
    case vc5 => exact ⟨rn, rfl, by simpa [Store.valid, hNn1, Store.next_write] using hv rn hmem⟩
    case vc6 => exact hok1
    case vc7 => simpa [List.contains, hns1] using hnd.not_mem_erase
    case vc8 =>
      rw [hns1, List.length_erase_of_mem hmem]
      have : (List.nodes h0 (some rl)).length - 1 < 9223372036854775807 := by omega
      exact Int.ofNat_lt.mpr this
    all_goals
      obtain ⟨⟨hok2, hns2⟩, hw2, hNn2, hkv2, hLn2, hL2⟩ := hPushFront
      simp only [hL1, hrl, hns1, hfind, cons, Option.toList_some, List.singleton_append] at hok2 hns2
      have hkey : ∀ q, (h2.heapNode.read q).Key = (h0.heapNode.read q).Key := fun q => by
        rw [(hkv2 q).1, (hkv1 q).1, Store.read_write]
        split <;> rename_i e <;> (try subst e) <;> rfl
      have hval : ∀ q, q ≠ rn → (h2.heapNode.read q).Val = (h0.heapNode.read q).Val := fun q hq => by
        rw [(hkv2 q).2, (hkv1 q).2, Store.read_write]; simp [hq]
      have hvr : (h2.heapNode.read rn).Val = v := by
        rw [(hkv2 rn).2, (hkv1 rn).2, Store.read_write]; simp
      obtain ⟨hokh, he, -⟩ := LRU.ok_moveFront hok0 hrl hmem ⟨hok2, hns2⟩ (hL2.trans hL1)
        (hLn2.trans hLn1) hkey hval
    case vc9 => exact hokh
    case vc10 => simp [Heap.at!, hL2, hL1]
    case vc11 =>
      have e : LRU.entries h2 (some rc) = ((h0.heapNode.read rn).Key, v) ::
          (LRU.entries h0 (some rc)).filter (fun x => decide ¬x.fst = (h0.heapNode.read rn).Key) := by
        rw [he]; simp [kv, hkey, hvr]
      rw [← e, List.take_of_length_le]
      obtain ⟨-, -, -, -, -, -, -, -, -, hl⟩ := hokh
      simp only [Heap.at!_some, Mem.store_LRU, hL2, hL1, hrl] at hl ⊢
      rw [LRU.entries_eq (by rw [hL2, hL1]; exact hrl), List.length_map]
      omega
    case vc12 => rw [hw2, hw1]
    case vc13 => rw [hLn2, hLn1]
    case vc14 => rw [hL2, hL1]
    case vc15 => rw [hL2, hL1]
    case vc16 => rw [hL2, hL1]
go_spec LRU.Put.correct

end spike.heap
