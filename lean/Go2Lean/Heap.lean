/-
A heap for the struct types that the programmer marks with `//lean:heap`
(issue #89, `docs/design/shared-memory.md` section 4).

This is the library of level 2. The spike (#89) wrote it, and the
translator uses it (#90): for each marked type, a structure with
`Option (Ref T)` for a pointer to a marked type, the heap `Mem` of the
package, and each function that uses the heap in `HeapM Mem`.
`spike/heap` has a doubly linked list and an LRU cache, with proofs.

- A pointer to a marked type `T` is `Option (Ref T)`: `none` is nil, and
  `some r` is the address `r`. `p == q` is the comparison of the addresses.
- The heap of a program is a structure with one `Store` for each marked type.
  `HasStore σ T` says where the store of `T` is in the heap `σ`. A write to
  the store of `T` does not change the store of another type, and the proofs
  get this fact from `simp` (the projections of a structure), with no
  separation logic.
- A function that reads or writes a marked type runs in `HeapM σ`, which is
  `StateT σ GoM`. A panic stops the program, so the error postcondition does
  not see the heap.
- A store is a map from addresses to values, and the number of addresses in
  use (`next`). `new` takes the address `next`. A read of an address is
  total: a pointer that is not nil always has a value, as in Go (the
  translator makes addresses only with `new`). So the only panic of a read
  or a write is nil.
- The values in a store are values of the value model: a field of a slice,
  a map or a struct type of a node is a field of the Lean structure, and
  `p.items[i] = v` reads the node, sets the element (`Slice.set`, which can
  panic) and writes the node back.
-/
import Go2Lean.Monad
import Go2Lean.Ptr

open Std.WP

namespace Go2Lean

/-- An address in the store of type `α`. `α` is only a tag: `Ref Node` and
`Ref List` are different types. -/
structure Ref (α : Type) where
  addr : Nat
  deriving Repr, Hashable

instance {α : Type} : Inhabited (Ref α) := ⟨⟨0⟩⟩

/-- Go `p == q` on two pointers: the addresses are the same. (`deriving`
would ask for `DecidableEq α`, which a tag does not need.) -/
instance {α : Type} : DecidableEq (Ref α) := fun a b =>
  if h : a.addr = b.addr then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; subst e; exact h rfl)

theorem Ref.ext_iff' {α : Type} (a b : Ref α) : a = b ↔ a.addr = b.addr := by
  cases a; cases b; simp

/-- The store of a marked type `α`: the values at the addresses below `next`. -/
structure Store (α : Type) where
  /-- The number of addresses in use; `new` takes this one. -/
  next : Nat
  /-- The value at each address. An address that is not in use has the zero
  value; no pointer of the program has such an address. -/
  cell : Nat → α

instance {α : Type} [Inhabited α] : Inhabited (Store α) := ⟨⟨0, fun _ => default⟩⟩

namespace Store

variable {α : Type}

/-- The value at `r`. -/
def read (s : Store α) (r : Ref α) : α := s.cell r.addr

/-- `s` with the value `v` at `r`. -/
def write (s : Store α) (r : Ref α) (v : α) : Store α :=
  { s with cell := fun a => if a = r.addr then v else s.cell a }

/-- A new address with the value `v`, and the store with it. -/
def alloc (s : Store α) (v : α) : Ref α × Store α :=
  (⟨s.next⟩, { next := s.next + 1, cell := fun a => if a = s.next then v else s.cell a })

/-- `r` is an address in use. -/
def valid (s : Store α) (r : Ref α) : Prop := r.addr < s.next

/-- Each address of `ns` is in use. (A definition, so that `simp` keeps it
as one fact.) -/
def allValid (s : Store α) (ns : List (Ref α)) : Prop := ∀ q ∈ ns, s.valid q

/-! Frame lemmas of a store: a write to one address leaves the others. -/

@[simp, go_simp] theorem read_write (s : Store α) (r q : Ref α) (v : α) :
    (s.write r v).read q = if q = r then v else s.read q := by
  simp only [read, write]
  by_cases h : q = r
  · subst h; simp
  · have : q.addr ≠ r.addr := fun e => h ((Ref.ext_iff' q r).mpr e)
    simp [h, this]

theorem read_write_same (s : Store α) (r : Ref α) (v : α) : (s.write r v).read r = v := by
  simp

theorem read_write_ne (s : Store α) (r q : Ref α) (v : α) (h : q ≠ r) :
    (s.write r v).read q = s.read q := by
  rw [read_write]; split
  · contradiction
  · rfl

@[simp, go_simp] theorem next_write (s : Store α) (r : Ref α) (v : α) : (s.write r v).next = s.next := rfl

@[simp, go_simp] theorem alloc_fst (s : Store α) (v : α) : (s.alloc v).1 = ⟨s.next⟩ := rfl

@[simp, go_simp] theorem next_alloc (s : Store α) (v : α) : (s.alloc v).2.next = s.next + 1 := rfl

@[simp, go_simp] theorem read_alloc (s : Store α) (v : α) (q : Ref α) :
    (s.alloc v).2.read q = if q.addr = s.next then v else s.read q := rfl

/-- `new` does not change a value at an address in use. -/
theorem read_alloc_valid (s : Store α) (v : α) (q : Ref α) (h : s.valid q) :
    (s.alloc v).2.read q = s.read q := by
  simp only [read_alloc, valid] at *
  rw [ite_eq_right_iff.mpr (by omega)]

/-- The new address is not in use before. -/
theorem alloc_fresh (s : Store α) (v : α) (q : Ref α) (h : s.valid q) : (s.alloc v).1 ≠ q := by
  intro e; subst e; simp [valid] at h

theorem valid_alloc (s : Store α) (v : α) (q : Ref α) (h : s.valid q) : (s.alloc v).2.valid q := by
  simp only [valid, next_alloc] at *; omega

theorem valid_alloc_new (s : Store α) (v : α) : (s.alloc v).2.valid (s.alloc v).1 := by
  simp [valid]

@[simp] theorem valid_write (s : Store α) (r q : Ref α) (v : α) :
    (s.write r v).valid q ↔ s.valid q := Iff.rfl

@[simp] theorem allValid_write (s : Store α) (r : Ref α) (v : α) (ns : List (Ref α)) :
    (s.write r v).allValid ns ↔ s.allValid ns := Iff.rfl


/-! ## Lists of nodes

A linked list in a store is a list of addresses. `dseg` says how the nodes
of a doubly linked list are linked; `reach` gives the nodes from a pointer
along a field, as `nodes(p)` in a contract. The frame lemmas say when a write
or a `new` does not change a segment. -/

/-- A doubly linked segment: from the pointer `p`, along `next`, the nodes are
`ns`, and the pointer after the last node is `e`. The `prev` of the first node
is `b`, and the `prev` of each other node is the node before it. -/
def dseg (s : Store α) (next prev : α → Option (Ref α)) :
    Option (Ref α) → Option (Ref α) → List (Ref α) → Option (Ref α) → Prop
  | p, _, [], e => p = e
  | p, b, r :: rs, e => p = some r ∧ prev (s.read r) = b ∧ dseg s next prev (next (s.read r)) (some r) rs e

section dseg
variable (next prev : α → Option (Ref α))

@[simp] theorem dseg_nil (s : Store α) (p b e : Option (Ref α)) :
    s.dseg next prev p b [] e ↔ p = e := Iff.rfl

@[simp] theorem dseg_cons (s : Store α) (p b e : Option (Ref α)) (r : Ref α) (rs : List (Ref α)) :
    s.dseg next prev p b (r :: rs) e ↔
      p = some r ∧ prev (s.read r) = b ∧ s.dseg next prev (next (s.read r)) (some r) rs e := Iff.rfl

theorem getLast?_cons_or (r : Ref α) (rs : List (Ref α)) (b : Option (Ref α)) :
    (r :: rs).getLast?.or b = rs.getLast?.or (some r) := by
  cases rs with
  | nil => simp
  | cons x xs => simp [List.getLast?_cons]

/-- A segment of two parts: the second part starts at the pointer after the
first, and the node before it is the last node of the first. -/
theorem dseg_append (s : Store α) (xs ys : List (Ref α)) (p b e : Option (Ref α)) :
    s.dseg next prev p b (xs ++ ys) e ↔
      ∃ m, s.dseg next prev p b xs m ∧ s.dseg next prev m (xs.getLast?.or b) ys e := by
  induction xs generalizing p b with
  | nil => simp
  | cons r rs ih =>
    simp only [List.cons_append, dseg_cons, ih, getLast?_cons_or]
    constructor
    · rintro ⟨h1, h2, m, h3, h4⟩; exact ⟨m, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨m, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, m, h3, h4⟩

/-- Frame: a write to a node that is not in the segment does not change it. -/
theorem dseg_write_not_mem (s : Store α) (r : Ref α) (v : α) (ns : List (Ref α))
    (p b e : Option (Ref α)) (h : r ∉ ns) :
    (s.write r v).dseg next prev p b ns e ↔ s.dseg next prev p b ns e := by
  induction ns generalizing p b with
  | nil => simp
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [dseg_cons, read_write_ne s r q v (Ne.symm h.1), ih _ _ h.2]

/-- Frame: a write that keeps the two links of a node does not change a
segment (a write of the key or of the value of a node). -/
theorem dseg_write_links (s : Store α) (r : Ref α) (v : α) (ns : List (Ref α))
    (p b e : Option (Ref α)) (hn : next v = next (s.read r)) (hp : prev v = prev (s.read r)) :
    (s.write r v).dseg next prev p b ns e ↔ s.dseg next prev p b ns e := by
  induction ns generalizing p b with
  | nil => simp
  | cons q qs ih =>
    simp only [dseg_cons, read_write]
    by_cases hq : q = r
    · subst hq; simp only [ite_true, hn, hp, ih]
    · simp only [hq, ite_false, ih]

/-- Frame: `new` does not change a segment of nodes in use. -/
theorem dseg_alloc (s : Store α) (v : α) (ns : List (Ref α)) (p b e : Option (Ref α))
    (h : ∀ q ∈ ns, s.valid q) :
    (s.alloc v).2.dseg next prev p b ns e ↔ s.dseg next prev p b ns e := by
  induction ns generalizing p b with
  | nil => simp
  | cons q qs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [dseg_cons, read_alloc_valid s v q h.1, ih _ _ h.2]

/-- A segment ends where it ends: the pointer after the last node is the
same for each segment with the same nodes. -/
theorem dseg_end_unique (s : Store α) (ns : List (Ref α)) (p b b' e e' : Option (Ref α))
    (h : s.dseg next prev p b ns e) (h' : s.dseg next prev p b' ns e') : e = e' := by
  induction ns generalizing p b b' with
  | nil => simp only [dseg_nil] at h h'; rw [← h, ← h']
  | cons q qs ih => exact ih _ _ _ h.2.2 h'.2.2

end dseg

/-- The nodes from `p` along `f`, at most `fuel` of them. -/
def walk (s : Store α) (f : α → Option (Ref α)) : Nat → Option (Ref α) → List (Ref α)
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some r => r :: s.walk f n (f (s.read r))

/-- The nodes from `p` along `f`, until nil: `nodes(p)` in a contract. A
list of nodes in use, each one time, has at most `s.next` nodes, so the walk
ends before the fuel does (`reach_eq_of_dseg`). The fuel is one more, so that
the nodes from a pointer that is not nil are not empty. -/
def reach (s : Store α) (f : α → Option (Ref α)) (p : Option (Ref α)) : List (Ref α) :=
  s.walk f (s.next + 1) p

/-- The number of nodes from `p`: `length(p)` in a contract, and a measure for
a loop that walks a list. -/
def length (s : Store α) (f : α → Option (Ref α)) (p : Option (Ref α)) : Nat :=
  (s.reach f p).length

/-- A list of different addresses in use has at most `next` of them. -/
theorem length_le_next (s : Store α) (ns : List (Ref α)) (hnd : ns.Nodup)
    (hv : ∀ q ∈ ns, s.valid q) : ns.length ≤ s.next := by
  suffices ∀ N (l : List (Ref α)), l.Nodup → (∀ q ∈ l, q.addr < N) → l.length ≤ N from
    this s.next ns hnd hv
  intro N
  induction N with
  | zero =>
    intro l _ hl
    cases l with
    | nil => simp
    | cons q _ => exact absurd (hl q (by simp)) (by omega)
  | succ N ih =>
    intro l hnd hl
    by_cases hm : (⟨N⟩ : Ref α) ∈ l
    · have hlen := List.length_erase_of_mem hm
      have := ih (l.erase ⟨N⟩) (hnd.erase _) (fun q hq => by
        rw [hnd.mem_erase_iff] at hq
        have h1 := hl q hq.2
        have h2 : q.addr ≠ N := fun e => hq.1 ((Ref.ext_iff' _ _).mpr e)
        omega)
      have : 0 < l.length := List.length_pos_of_mem hm
      omega
    · have := ih l hnd (fun q hq => by
        have h1 := hl q hq
        have h2 : q.addr ≠ N := by
          intro e
          have : q = ⟨N⟩ := (Ref.ext_iff' _ _).mpr e
          exact hm (this ▸ hq)
        omega)
      omega

theorem walk_of_dseg (s : Store α) (next prev : α → Option (Ref α)) (ns : List (Ref α))
    (p b : Option (Ref α)) (h : s.dseg next prev p b ns none) (n : Nat) (hn : ns.length ≤ n) :
    s.walk next n p = ns := by
  induction ns generalizing p b n with
  | nil =>
    simp only [dseg_nil] at h; subst h
    cases n <;> rfl
  | cons q qs ih =>
    obtain ⟨rfl, _, h⟩ := h
    cases n with
    | zero => simp at hn
    | succ n => simp only [walk, ih _ _ h n (by simp at hn; omega)]

/-- The nodes of a doubly linked list, each one time and in use, are `reach`. -/
theorem reach_eq_of_dseg (s : Store α) (next prev : α → Option (Ref α)) (ns : List (Ref α))
    (p b : Option (Ref α)) (h : s.dseg next prev p b ns none) (hnd : ns.Nodup)
    (hv : ∀ q ∈ ns, s.valid q) : s.reach next p = ns :=
  walk_of_dseg s next prev ns p b h _ (Nat.le_succ_of_le (length_le_next s ns hnd hv))


@[simp] theorem reach_none (s : Store α) (f : α → Option (Ref α)) : s.reach f none = [] := rfl

@[simp] theorem length_none (s : Store α) (f : α → Option (Ref α)) : s.length f none = 0 := by
  simp [length]

/-- A walk along a doubly linked list: if the nodes from `some r` are the
nodes of the list from index `k`, then `r` is node `k`, and the nodes from
the next of `r` are the nodes from index `k + 1`. A loop that walks a list
(`for p := l.head; p != nil; p = p.next`) uses it. -/
theorem reach_some_head (s : Store α) (f : α → Option (Ref α)) (r q : Ref α) (qs : List (Ref α))
    (h : s.reach f (some r) = q :: qs) : r = q := by
  unfold reach at h
  simp only [walk, List.cons.injEq] at h; exact h.1

theorem reach_step (s : Store α) (next prev : α → Option (Ref α)) (hd : Option (Ref α))
    (ns : List (Ref α)) (hds : s.dseg next prev hd none ns none) (hnd : ns.Nodup)
    (hv : s.allValid ns) (k : Nat) (r : Ref α) (hp : s.reach next (some r) = ns.drop k) :
    ns.drop k = r :: s.reach next (next (s.read r)) := by
  have e := List.take_append_drop k ns
  rw [← e, dseg_append] at hds
  obtain ⟨m, _, hm⟩ := hds
  have hnd2 : (ns.drop k).Nodup := hnd.sublist (List.drop_sublist _ _)
  have hv2 : ∀ q ∈ ns.drop k, s.valid q := fun q hq => hv q (List.mem_of_mem_drop hq)
  cases hk : ns.drop k with
  | nil =>
    rw [hk] at hp
    simp [reach, walk] at hp
  | cons q qs =>
    rw [hk] at hm hnd2 hv2 hp
    obtain ⟨rfl, _, hq⟩ := hm
    obtain rfl := reach_some_head s next r q qs hp
    simp only [List.nodup_cons] at hnd2
    rw [reach_eq_of_dseg s next prev qs _ _ hq hnd2.2 (fun q hq => hv2 q (by simp [hq]))]

/-- A doubly linked list from `p` to nil, with `b` as the `prev` of its first
node, its nodes each one time and in use: these are `reach next p`. -/
def dlist (s : Store α) (next prev : α → Option (Ref α)) (p b : Option (Ref α)) : Prop :=
  s.dseg next prev p b (s.reach next p) none ∧ (s.reach next p).Nodup ∧
    ∀ q ∈ s.reach next p, s.valid q

theorem dlist_iff (s : Store α) (next prev : α → Option (Ref α)) (p b : Option (Ref α)) :
    s.dlist next prev p b ↔ ∃ ns, s.dseg next prev p b ns none ∧ ns.Nodup ∧ ∀ q ∈ ns, s.valid q := by
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨ns, h1, h2, h3⟩
    rw [dlist, reach_eq_of_dseg s next prev ns p b h1 h2 h3]
    exact ⟨h1, h2, h3⟩

/-! ## Frames for allocation (#90, #134)

A package variable may be rebound to a new node while other variables
still point into the old store. A caller needs a fact about all the old
addresses, including ones reachable through other package variables. -/

/-- Going from `s` to `t` adds cells and preserves every allocated cell of `s`.
No claim is made about the old contents of unallocated addresses. -/
structure Extends (s t : Store α) : Prop where
  next_le : s.next ≤ t.next
  read_eq : ∀ q, s.valid q → t.read q = s.read q

namespace Extends

variable {s t u : Store α}

theorem refl (s : Store α) : Extends s s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem valid (h : Extends s t) {q : Ref α} (hq : s.valid q) : t.valid q :=
  Nat.lt_of_lt_of_le hq h.next_le

theorem trans (h : Extends s t) (h' : Extends t u) : Extends s u :=
  ⟨Nat.le_trans h.next_le h'.next_le, fun q hq =>
    (h'.read_eq q (h.valid hq)).trans (h.read_eq q hq)⟩

/-- A write to a newly allocated node preserves the old frame. -/
theorem write_new (h : Extends s t) (r : Ref α) (v : α) (hr : s.next ≤ r.addr) :
    Extends s (t.write r v) := by
  refine ⟨h.next_le, fun q hq => ?_⟩
  have hne : q ≠ r := by
    intro e
    subst q
    exact Nat.not_lt_of_ge hr hq
  exact (t.read_write_ne r q v hne).trans (h.read_eq q hq)

/-- A valid list of nodes keeps its links after any number of allocations. -/
theorem dseg (h : Extends s t) (next prev : α → Option (Ref α))
    (ns : List (Ref α)) (p b e : Option (Ref α)) (hv : s.allValid ns) :
    t.dseg next prev p b ns e ↔ s.dseg next prev p b ns e := by
  induction ns generalizing p b with
  | nil => rfl
  | cons q qs ih =>
    have hq := h.read_eq q (hv q (by simp))
    have ht : s.allValid qs := fun r hr => hv r (List.mem_cons_of_mem _ hr)
    simp only [dseg_cons, hq, ih _ _ ht]

/-- The validity and acyclicity hypotheses in `dlist` matter because
`reach` bounds its walk by the size of the store. -/
theorem reach_eq (h : Extends s t) (next prev : α → Option (Ref α))
    (p b : Option (Ref α)) (hl : s.dlist next prev p b) :
    t.reach next p = s.reach next p :=
  t.reach_eq_of_dseg next prev _ p b ((h.dseg next prev _ p b none hl.2.2).mpr hl.1)
    hl.2.1 (fun q hq => h.valid (hl.2.2 q hq))

end Extends

@[simp, go_simp] theorem extends_alloc (s : Store α) (v : α) : Extends s (s.alloc v).2 :=
  ⟨Nat.le_succ _, s.read_alloc_valid v⟩

end Store

/-- The store of the marked type `α` in the heap `σ`. The translator makes
one instance for each marked type, with the field of `σ` for `α`. -/
class HasStore (σ : Type) (α : Type) where
  store : σ → Store α
  setStore : σ → Store α → σ
  store_setStore : ∀ h s, store (setStore h s) = s

attribute [simp] HasStore.store_setStore

/-- A function that reads or writes a marked type. -/
abbrev HeapM (σ : Type) := StateT σ GoM

/-! ## One state for the heap, the inputs and the variables of the package

The translator makes one structure `Mem` for each package with marked types
(issue #90): the world of the inputs (`World`, issue #138) and one store for
each marked type. Later the package-level variables that change (issue #134)
are more fields of it. So there is one state monad, `HeapM Mem`, and not one
monad for each kind of state:

- a function in `GoM` (no state) is lifted into `HeapM Mem` by the
  `MonadLift` of `StateT` (`Spec.monadLift_StateT`), as before;
- a function in `GoIO` (`StateT World GoM`) is lifted into `HeapM σ` for
  each `σ` with a world (`HasWorld σ`): it runs on the world of the heap, and
  the stores do not change (`Heap.monadLift_GoIO`, a `@[spec]` lemma);
- a function that uses the heap, directly or by a call, is in `HeapM Mem`,
  also if it reads an input. A function in `GoIO` never calls one: it is in
  `HeapM Mem` then.
-/

/-- The world of the inputs in the state `σ`. -/
class HasWorld (σ : Type) where
  world : σ → World
  setWorld : σ → World → σ
  world_setWorld : ∀ h w, world (setWorld h w) = w

attribute [simp] HasWorld.world_setWorld

/-- A function that reads an input (`GoIO`) runs in `HeapM σ` on the world of
`σ`. The priority is low, so that a function in `GoM` is lifted directly
(`StateT.lift`), as in `GoIO`. -/
instance (priority := low) instMonadLiftGoIOHeapM {σ : Type} [HasWorld σ] :
    MonadLift GoIO (HeapM σ) where
  monadLift x := fun h => do
    let (a, w) ← x.run (HasWorld.world h)
    pure (a, HasWorld.setWorld h w)

/-- `vcgen` at a call of a `GoIO` function in `HeapM σ`: the contract of the
call is about the world of the heap, and the rest of the heap does not
change. -/
@[spec] theorem Heap.monadLift_GoIO {σ α : Type} [HasWorld σ] (x : GoIO α)
    (post : α → σ → Prop) (eposts : GoError → Prop) :
    Triple (MonadLift.monadLift x : HeapM σ α)
      (fun h => wp x (fun a w => post a (HasWorld.setWorld h w)) eposts (HasWorld.world h))
      post eposts := by
  constructor
  intro h hp
  simp only [MonadLift.monadLift, StateT.wp_apply_eq] at *
  refine WPMonad.bind_le_wp_bind (m := GoM) _ _ _ _ ?_
  refine WP.wp_monotone_post (x := x.run (HasWorld.world h)) ?_ hp
  intro ⟨a, w⟩ hq
  exact WPMonad.pure_le_wp_pure (m := GoM) _ _ _ hq

/-! ## Calls between packages with separate Mem types (#90, #134)

The caller owns one store for each reachable marked type, one copy of each
package variable and a single world. A package projection selects the
callee's fields and writes them back on success. In particular two imports
of the same dependency must select the same fields, also via an indirect
import. The caller supplies the projection explicitly at the call. -/
namespace Heap

/-- The view of the caller's state σ used by a callee with state τ.
Writing back a view preserves all fields outside the view, as witnessed
for each such field by the premise of `liftPackage_frame`. -/
structure Package (σ τ : Type) [HasWorld σ] [HasWorld τ] where
  get : σ → τ
  put : σ → τ → σ
  get_put : ∀ h t, get (put h t) = t
  put_get : ∀ h, put h (get h) = h
  put_put : ∀ h t u, put (put h t) u = put h u
  world_get : ∀ h, HasWorld.world (get h) = HasWorld.world h

variable {σ τ υ α β : Type} [HasWorld σ] [HasWorld τ] [HasWorld υ]

/-- A callee that consumes inputs advances the caller's world. -/
@[simp] theorem Package.world_put (p : Package σ τ) (h : σ) (t : τ) :
    HasWorld.world (p.put h t) = HasWorld.world t := by
  rw [← p.world_get (p.put h t), p.get_put]

/-- Project through a direct import to one of its dependencies. -/
def Package.comp (p : Package σ τ) (q : Package τ υ) : Package σ υ where
  get h := q.get (p.get h)
  put h u := p.put h (q.put (p.get h) u)
  get_put h u := by rw [p.get_put, q.get_put]
  put_get h := by rw [q.put_get, p.put_get]
  put_put h u v := by rw [p.get_put, q.put_put, p.put_put]
  world_get h := by rw [q.world_get, p.world_get]

/-- Run a function of another package and write its state back. On panic
or exit there is no final state in GoM. -/
def liftPackage (p : Package σ τ) (x : HeapM τ α) : HeapM σ α := fun h => do
  let (a, t) ← x.run (p.get h)
  pure (a, p.put h t)

theorem liftPackage_ok (p : Package σ τ) (x : HeapM τ α) (h : σ) (a : α) (t : τ)
    (hx : x.run (p.get h) = .ok (a, t)) :
    (liftPackage p x).run h = .ok (a, p.put h t) := by
  rw [StateT.run, liftPackage, hx]
  rfl

theorem liftPackage_error (p : Package σ τ) (x : HeapM τ α) (h : σ) (e : GoError)
    (hx : x.run (p.get h) = .error e) :
    (liftPackage p x).run h = .error e := by
  rw [StateT.run, liftPackage, hx]
  rfl

/-- A field outside the callee's view is unchanged by the call. -/
theorem liftPackage_frame (p : Package σ τ) (x : HeapM τ α) (f : σ → β)
    (hf : ∀ h t, f (p.put h t) = f h) {h h' : σ} {a : α}
    (hr : (liftPackage p x).run h = .ok (a, h')) : f h' = f h := by
  cases hx : x.run (p.get h) with
  | error e => rw [liftPackage_error p x h e hx] at hr; contradiction
  | ok r =>
    rw [liftPackage_ok p x h r.1 r.2 hx] at hr
    rw [← (Prod.mk.inj (Except.ok.inj hr)).2, hf]

/-- Nested calls use the same state and world as the composed projection. -/
theorem liftPackage_comp (p : Package σ τ) (q : Package τ υ) (x : HeapM υ α) :
    liftPackage p (liftPackage q x) = liftPackage (p.comp q) x := by
  funext h
  cases hx : x.run (q.get (p.get h)) with
  | error e =>
    exact (liftPackage_error p _ h _ (liftPackage_error q x _ e hx)).trans
      (liftPackage_error (p.comp q) x h e hx).symm
  | ok r =>
    exact (liftPackage_ok p _ h _ _ (liftPackage_ok q x _ r.1 r.2 hx)).trans
      (liftPackage_ok (p.comp q) x h r.1 r.2 hx).symm

/-- Use the callee's own specification with the caller's postcondition
on the updated state. The error postcondition is shared. -/
@[spec] theorem liftPackage_spec (p : Package σ τ) (x : HeapM τ α)
    (post : α → σ → Prop) (eposts : GoError → Prop) :
    Triple (liftPackage p x)
      (fun h => wp x (fun a t => post a (p.put h t)) eposts (p.get h))
      post eposts := by
  constructor
  intro h hp
  simp only [StateT.wp_apply_eq] at *
  refine WPMonad.bind_le_wp_bind (m := GoM) _ _ _ _ ?_
  refine WP.wp_monotone_post (x := x.run (p.get h)) ?_ hp
  intro ⟨a, t⟩ hq
  exact WPMonad.pure_le_wp_pure (m := GoM) _ _ _ hq

end Heap

/-- Soundness for `HeapM`: if the triple is proved and the precondition is
true, then the function returns a value from each heap, and the
postcondition is true for it. A contract that does not read the heap has
this form, as one in `GoIO` (`GoIO.ok_of_triple`). -/
theorem HeapM.ok_of_triple {σ α : Type} {x : HeapM σ α} {P : Prop} {Q : α → Prop}
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄) (hp : P) (s : σ) :
    ∃ r, x.run' s = .ok r ∧ Q r := by
  have h1 := h.le_wp s hp
  rw [StateT.wp_apply_eq] at h1
  obtain ⟨r, hr, hq⟩ :=
    GoM.ok_of_triple (x := x.run s) (P := True) (Q := fun p => Q p.1) ⟨fun _ => h1⟩ trivial
  refine ⟨r.1, ?_, hq⟩
  change (fun p => p.1) <$> x.run s = _
  rw [hr]; rfl

/-- A triple of a `HeapM` function is false if its precondition is true and
the function panics, or returns a value for which the postcondition is
false, from one heap (`go2lean refute`, from the empty heap). -/
theorem HeapM.not_triple {σ α : Type} {x : HeapM σ α} {P : Prop} {Q : α → Prop} [DecidablePred Q]
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄) (hp : P) (s : σ)
    (hx : GoM.refutes (x.run' s) Q = true) : False := by
  obtain ⟨r, hr, hq⟩ := HeapM.ok_of_triple h hp s
  rw [hr] at hx
  simp [GoM.refutes, hq] at hx

/-- The same, with an error postcondition (`//lean:may_panic`). -/
theorem HeapM.not_triple_mayPanic {σ α : Type} {x : HeapM σ α} {P : Prop} {Q : α → Prop}
    {E : GoError → Prop} [DecidablePred Q]
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r; E ⦄) (hp : P) (s : σ)
    (hx : GoM.refutesOk (x.run' s) Q = true) : False := by
  have h1 := h.le_wp s hp
  rw [StateT.wp_apply_eq] at h1
  have := Except.of_eq_wp (prog := x.run s) rfl
    (fun r => match r with | .ok a => Q a.1 | .error e => E e) h1
  change GoM.refutesOk ((fun p => p.1) <$> x.run s) Q = true at hx
  cases hr : x.run s with
  | ok a =>
    rw [hr] at this hx
    have hq : Q a.1 := this
    have : ((fun p => p.1) <$> (Except.ok a : GoM (α × σ))) = .ok a.1 := rfl
    rw [this] at hx
    simp [GoM.refutesOk, hq] at hx
  | error e =>
    rw [hr] at hx
    have : ((fun p => p.1) <$> (Except.error e : GoM (α × σ))) = .error e := rfl
    rw [this] at hx
    simp [GoM.refutesOk] at hx

/-- Soundness for the contract of a `HeapM` function (issue #90): the
precondition names the heap at the call `h0`, and the postcondition is a
part `Q` about the result and a part `F` about the heaps (the default frame,
and the parts of the contract that read the heap). If the precondition is
true at the heap `s`, the function returns a value for which `Q` is true. -/
theorem HeapM.ok_of_triple_at {σ α : Type} {x : HeapM σ α} {P : Prop} {Q : α → Prop}
    {F : σ → α → σ → Prop}
    (h : ∀ h0, ⦃ fun h => h = h0 ∧ P ⦄ x ⦃ fun r h => Q r ∧ F h0 r h ⦄) (hp : P) (s : σ) :
    ∃ r, x.run' s = .ok r ∧ Q r := by
  have h1 := (h s).le_wp s ⟨rfl, hp⟩
  have h2 := WP.wp_monotone_post (x := x) (post := fun r h => Q r ∧ F s r h)
    (post' := fun r _ => Q r) (eposts := Lean.Order.bot) (fun _ _ hq => hq.1) s h1
  rw [StateT.wp_apply_eq] at h2
  obtain ⟨r, hr, hq⟩ :=
    GoM.ok_of_triple (x := x.run s) (P := True) (Q := fun p => Q p.1) ⟨fun _ => h2⟩ trivial
  refine ⟨r.1, ?_, hq⟩
  change (fun p => p.1) <$> x.run s = _
  rw [hr]; rfl

/-- `go2lean refute` for the contract of a `HeapM` function: it is false if
its precondition is true and the function panics, or returns a value for
which `Q` is false, from one heap. -/
theorem HeapM.not_triple_at {σ α : Type} {x : HeapM σ α} {P : Prop} {Q : α → Prop}
    {F : σ → α → σ → Prop} [DecidablePred Q]
    (h : ∀ h0, ⦃ fun h => h = h0 ∧ P ⦄ x ⦃ fun r h => Q r ∧ F h0 r h ⦄) (hp : P) (s : σ)
    (hx : GoM.refutes (x.run' s) Q = true) : False := by
  obtain ⟨r, hr, hq⟩ := HeapM.ok_of_triple_at h hp s
  rw [hr] at hx
  simp [GoM.refutes, hq] at hx

/-- The same, with an error postcondition (`//lean:may_panic`). -/
theorem HeapM.not_triple_at_mayPanic {σ α : Type} {x : HeapM σ α} {P : Prop} {Q : α → Prop}
    {F : σ → α → σ → Prop} {E : GoError → Prop} [DecidablePred Q]
    (h : ∀ h0, ⦃ fun h => h = h0 ∧ P ⦄ x ⦃ fun r h => Q r ∧ F h0 r h; E ⦄) (hp : P) (s : σ)
    (hx : GoM.refutesOk (x.run' s) Q = true) : False := by
  have h1 := (h s).le_wp s ⟨rfl, hp⟩
  have h2 := WP.wp_monotone_post (x := x) (post := fun r h => Q r ∧ F s r h)
    (post' := fun r _ => Q r) (eposts := E) (fun _ _ hq => hq.1) s h1
  rw [StateT.wp_apply_eq] at h2
  have := Except.of_eq_wp (prog := x.run s) rfl
    (fun r => match r with | .ok a => Q a.1 | .error e => E e) h2
  change GoM.refutesOk ((fun p => p.1) <$> x.run s) Q = true at hx
  cases hr : x.run s with
  | ok a =>
    rw [hr] at this hx
    have hq : Q a.1 := this
    have : ((fun p => p.1) <$> (Except.ok a : GoM (α × σ))) = .ok a.1 := rfl
    rw [this] at hx
    simp [GoM.refutesOk, hq] at hx
  | error e =>
    rw [hr] at hx
    have : ((fun p => p.1) <$> (Except.error e : GoM (α × σ))) = .error e := rfl
    rw [this] at hx
    simp [GoM.refutesOk] at hx

/-- At a concrete input heap, keep the result and the final heap together.
Only the user postcondition needs to be decidable for a refutation. The
default frame can include equality of stores, which contain functions. -/
theorem HeapM.post_at {σ α : Type} {x : HeapM σ α} {P : σ → Prop}
    {Q F : σ → α → σ → Prop} {E : GoError → Prop}
    (h : ∀ h0, ⦃ fun h => h = h0 ∧ P h ⦄ x ⦃ fun r h => Q h0 r h ∧ F h0 r h; E ⦄)
    (s : σ) (hp : P s) :
    ⦃ True ⦄ x.run s ⦃ fun p => Q s p.1 p.2; E ⦄ := by
  have h1 := (h s).le_wp s ⟨rfl, hp⟩
  have h2 := WP.wp_monotone_post (x := x) (post := fun r h => Q s r h ∧ F s r h)
    (post' := Q s) (eposts := E) (fun _ _ hq => hq.1) s h1
  rw [StateT.wp_apply_eq] at h2
  exact ⟨fun _ => h2⟩

/-- Refute a heap contract at a pointer input (#90). The precondition
can read the input heap, and the postcondition can compare it with the
final heap, including expressions such as `old(s.n)`. -/
theorem HeapM.not_triple_state {σ α : Type} {x : HeapM σ α} {P : σ → Prop}
    {Q F : σ → α → σ → Prop}
    (h : ∀ h0, ⦃ fun h => h = h0 ∧ P h ⦄ x ⦃ fun r h => Q h0 r h ∧ F h0 r h ⦄)
    (s : σ) (hp : P s) [DecidablePred (fun p : α × σ => Q s p.1 p.2)]
    (hx : GoM.refutes (x.run s) (fun p => Q s p.1 p.2) = true) : False :=
  GoM.not_triple (HeapM.post_at h s hp) trivial hx

/-- With `//lean:may_panic`, only a normal return can refute the
postcondition. -/
theorem HeapM.not_triple_state_mayPanic {σ α : Type} {x : HeapM σ α} {P : σ → Prop}
    {Q F : σ → α → σ → Prop} {E : GoError → Prop}
    (h : ∀ h0, ⦃ fun h => h = h0 ∧ P h ⦄ x ⦃ fun r h => Q h0 r h ∧ F h0 r h; E ⦄)
    (s : σ) (hp : P s) [DecidablePred (fun p : α × σ => Q s p.1 p.2)]
    (hx : GoM.refutesOk (x.run s) (fun p => Q s p.1 p.2) = true) : False :=
  GoM.not_triple_mayPanic (HeapM.post_at h s hp) trivial hx

namespace Heap

variable {σ α : Type} [HasStore σ α]

/-- The value at the pointer `p` in the heap `h`, for contracts: a nil
pointer reads as the zero value, as a contract reads a pointer of the value
model. -/
def at! [Inhabited α] (h : σ) (p : Option (Ref α)) : α :=
  match p with
  | some r => (HasStore.store h).read r
  | none => default

@[simp] theorem at!_some [Inhabited α] (h : σ) (r : Ref α) :
    at! h (some r) = (HasStore.store h).read r := rfl

/-- The address of a pointer that is not nil, or a panic. -/
@[spec] def addr (p : Option (Ref α)) : HeapM σ (Ref α) :=
  match p with
  | some r => pure r
  | none => throw (.panic "invalid memory address or nil pointer dereference")

/-- Go `*p`: the value at `p`. It panics if `p` is nil. -/
@[spec] def load (p : Option (Ref α)) : HeapM σ α := do
  let r ← addr p
  let h ← get
  return (HasStore.store h).read r

/-- Go `*p = v`. It panics if `p` is nil. -/
@[spec] def store (p : Option (Ref α)) (v : α) : HeapM σ Unit := do
  let r ← addr p
  modify fun h => HasStore.setStore h ((HasStore.store h).write r v)

/-- A change through a pointer, such as `p.f = v` or `p.items[i] = v`: `f`
changes the value, in the value model (it can panic). It panics if `p` is
nil. -/
@[spec] def modify (p : Option (Ref α)) (f : α → GoM α) : HeapM σ Unit := do
  let v ← load p
  let v' ← (f v : GoM α)
  store p v'

/-- Go `&T{…}` and `new(T)`: a new address with the value `v`. -/
@[spec] def new (v : α) : HeapM σ (Option (Ref α)) :=
  modifyGet fun h =>
    let (r, s) := (HasStore.store h).alloc v
    (some r, HasStore.setStore h s)

/-- The facts of the precondition about the heap at the call `h0` can be
hypotheses of the proof: a proof of a triple whose precondition is
`h = h0 ∧ P h` can assume `P h0`, and then prove the triple with the
precondition `h = h0` only. The contract of a `HeapM` function has this
form. Keep the same exceptional postcondition in both triples so this
step also applies to `//lean:may_panic` without weakening ordinary proofs. -/
theorem triple_at {β : Type} {x : HeapM σ β} {h0 : σ} {P : σ → Prop} {Q : β → σ → Prop}
    {E : GoError → Prop}
    (hx : P h0 → ⦃ fun h => h = h0 ⦄ x ⦃ Q; E ⦄) :
    ⦃ fun h => h = h0 ∧ P h ⦄ x ⦃ Q; E ⦄ := by
  constructor
  intro h ⟨e, hp⟩
  subst e
  exact (hx hp).le_wp h rfl

/-- The form of a contract that `vcgen` uses at a call. A contract of a
`HeapM` function is proved for each heap at the call `h0`:
`⦃ fun h => h = h0 ∧ P h ⦄ x ⦃ Q h0 ⦄`. At a call, `vcgen` needs a triple
whose postcondition is the rest of the caller (`post`): the caller must show
`P` of the heap now, and that `post` is true of each result and heap that
`Q` permits. `go_heap_spec` makes this triple from the contract. -/
theorem triple_call {β : Type} {x : HeapM σ β} {P : σ → Prop} {Q : σ → β → σ → Prop}
    (hx : ∀ h0, ⦃ fun h => h = h0 ∧ P h ⦄ x ⦃ Q h0 ⦄) (post : β → σ → Prop) :
    ⦃ fun h => P h ∧ ∀ r h', Q h r h' → post r h' ⦄ x ⦃ post ⦄ := by
  constructor
  intro h ⟨hp, hq⟩
  have := (hx h).le_wp h ⟨rfl, hp⟩
  exact WP.wp_monotone_post (x := x) (fun r h' => hq r h') h this

/-- The postcondition of the call of the function `name`, as a hypothesis
of a verification condition. It is the proposition `p`; the name is only a
mark, so that `go_mem` can give the hypothesis the name `h<name>` (for
`List.Remove`, `hRemove`). -/
def Post (_name : String) (p : Prop) : Prop := p

theorem Post.def (name : String) (p : Prop) : Post name p ↔ p := Iff.rfl

/-- `triple_call` with a name for the postcondition of the call, and an
error postcondition (`//lean:may_panic`). `go_spec F.correct` makes
`F.correct.call` with it, for a contract of a function in `HeapM`
(issue #90): `∀ args h0, ⦃ fun h => h = h0 ∧ P h ⦄ F args ⦃ Q h0; E ⦄`. -/
theorem triple_call_named {β : Type} (name : String) {x : HeapM σ β} {P : σ → Prop}
    {Q : σ → β → σ → Prop} {E : GoError → Prop}
    (hx : ∀ h0, ⦃ fun h => h = h0 ∧ P h ⦄ x ⦃ Q h0; E ⦄) (post : β → σ → Prop) :
    ⦃ fun h => P h ∧ ∀ r h', Post name (Q h r h') → post r h' ⦄ x ⦃ post; E ⦄ := by
  constructor
  intro h ⟨hp, hq⟩
  have := (hx h).le_wp h ⟨rfl, hp⟩
  exact WP.wp_monotone_post (x := x) (fun r h' => hq r h') h this

end Heap

end Go2Lean

open Lean Elab Tactic Meta in
/-- `go_split_ands` splits each hypothesis `a ∧ b`, and each `∃ x, p x`. -/
elab "go_split_ands" : tactic => do
  for _ in [0:256] do
    let some h ← withMainContext do
        (← getLCtx).findDeclM? fun d => do
          if d.isImplementationDetail then return none
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then return some d.fvarId
          return none
      | return
    liftMetaTactic fun g => do
      let gs ← g.cases h
      return gs.toList.map (·.mvarId)

open Lean Elab Tactic Meta in
/-- `go_ne_symm` adds `b ≠ a` for each hypothesis `a ≠ b` (or `¬ a = b`) of
addresses, so that `simp` decides `if b = a` as well as `if a = b`. -/
elab "go_ne_symm" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some p := ty.not? | continue
    let some (t, a, b) := p.eq? | continue
    unless (← whnfR t).isAppOf ``Go2Lean.Ref do continue
    let pf ← mkAppM ``Ne.symm #[mkFVar d.fvarId]
    let ty' ← mkAppM ``Ne #[b, a]
    liftMetaTactic fun g => do
      let (_, g') ← (← g.assert (← mkFreshUserName `hne) ty' pf).intro1
      return [g']

/-- `go_heap_simp` puts a verification condition of a `HeapM` function in a
normal form: it splits the hypotheses, substitutes the pointers and the heap
at the call, and reads each store through the writes (`Store.read_write`):
a read of the address that was written is the new value, and a read of
another address is the old value. A store of another type is not changed by
a write (the `simp` lemmas of `HasStore`). -/
syntax "go_heap_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| go_heap_simp) => `(tactic| go_heap_simp [])
  | `(tactic| go_heap_simp [$ls,*]) => `(tactic| (
    go_split_ands <;> (try subst_vars) <;>
    (try simp only [Option.some.injEq] at *) <;> (try subst_vars) <;>
    (try simp only [ne_eq] at *) <;> go_ne_symm <;>
    simp_all [Go2Lean.Heap.at!, $ls,*] <;>
    (try (go_split_ands <;> go_ne_symm <;> (try simp_all [Go2Lean.Heap.at!, $ls,*])))))

open Lean Elab Tactic Meta in
/-- `go_subst_some h`, with `h : e = some x`: for each other hypothesis
`e = some y` with a variable `y`, it substitutes `x` for `y`. A verification
condition loads a pointer field one time for each use (`(← load c).order`),
and each load gives a new variable; a contract fact such as
`h : c.order = some rl` says that they are all `rl`. -/
elab "go_subst_some " h:term : tactic => do
  for _ in [0:64] do
    let found ← withMainContext do
      let hv ← elabTerm h none
      let ty ← instantiateMVars (← inferType hv)
      let some (_, e, rhs) := ty.eq? | throwError "go_subst_some: not an equation: {ty}"
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        let some (_, e', rhs') := t.eq? | continue
        unless rhs'.isAppOfArity ``Option.some 2 && (rhs'.getArg! 1).isFVar do continue
        if rhs' == rhs then continue
        unless ← isDefEq e' e do continue
        -- `y = x`: `substCore` replaces `y`, the left side.
        let pf ← mkAppM ``Option.some.inj #[← mkEqTrans (← mkEqSymm d.toExpr) hv]
        return some pf
      return none
    let some pf := found | return
    liftMetaTactic fun g => do
      let (fv, g) ← (← g.assert (← mkFreshUserName `e) (← inferType pf) pf).intro1P
      let (_, g) ← substCore g fv (symm := false)
      return [g]

namespace Go2Lean.Heap

open Lean Elab Tactic Meta

/-- For each two hypotheses `e = some x` and `e = some y`, with `x` and `y`
variables, substitute `x` for `y`. A verification condition loads a pointer
one time for each use (`(← Heap.load c).order`), and each load gives a new
variable with such a fact; they are all the same address. -/
partial def substSomes (g : MVarId) : MetaM MVarId := g.withContext do
  let mut seen : Array (Expr × Expr × FVarId) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, e, rhs) := t.eq? | continue
    unless rhs.isAppOfArity ``Option.some 2 && (rhs.getArg! 1).isFVar do continue
    for (e', rhs', hid) in seen do
      if rhs' == rhs then continue
      unless ← withNewMCtxDepth (withTransparency .instances (isDefEq e' e)) do continue
      -- d : e = some y, hid : e = some x; y = x replaces y.
      let pf ← mkAppM ``Option.some.inj #[← mkEqTrans (← mkEqSymm d.toExpr) (mkFVar hid)]
      let (fv, g') ← (← g.assert (← mkFreshUserName `e) (← inferType pf) pf).intro1P
      let some (_, l, _) := (← g'.withContext fv.getType).eq? | return g
      unless l.isFVar do return g
      let (_, g') ← substCore g' fv (symm := false)
      return ← substSomes g'
    seen := seen.push (e, rhs, d.fvarId)
  return g

/-- For each hypothesis `x = y` of two variables, substitute the one that
is declared first for the other: so the heap at the call keeps its name `h0`
when a condition says `h = h0`. -/
partial def substVarEqs (g : MVarId) : MetaM MVarId := g.withContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, a, b) := t.eq? | continue
    unless a.isFVar && b.isFVar && a != b do continue
    let some da := lctx.find? a.fvarId! | continue
    let some db := lctx.find? b.fvarId! | continue
    if da.isLet || db.isLet then continue
    -- Replace the later variable by the earlier one.
    let symm := da.index < db.index
    let some (_, g') ← observing? (substCore g d.fvarId (symm := symm)) | continue
    return ← substVarEqs g'
  return g

/-- A fresh name for a hypothesis: `base`, else `base_1`, `base_2`, …. -/
def freshHypName (base : Name) : MetaM Name := do
  let lctx ← getLCtx
  if (lctx.findFromUserName? base).isNone then return base
  let mut i := 1
  repeat
    let n := base.appendIndexAfter i
    if (lctx.findFromUserName? n).isNone then return n
    i := i + 1
  return base

/-- Names the hypotheses of a verification condition: the postcondition of
a call of `F` (marked `Heap.Post "F"`) is `hF` (`hF_1` for the next call of
`F`), and a branch condition (`b = true`, `b = false`, or their negation,
for a `Bool` `b`) that has no name is `hif`, `hif_1`, …, a load `p = some r`
with no name is `hsome`, `hsome_1`, …, and the heaps after the heap at the
call `h0` are `h1`, `h2`, … in order. -/
def nameHyps (g : MVarId) : MetaM MVarId := do
  let mut g := g
  let ids ← g.withContext do return (← getLCtx).getFVarIds
  for fv in ids do
    g ← g.withContext do
      let d ← fv.getDecl
      if d.isImplementationDetail then return g
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Go2Lean.Heap.Post 2 then
        let .lit (.strVal nm) := (t.getArg! 0) | return g
        let g ← g.replaceLocalDeclDefEq fv (t.getArg! 1)
        g.withContext do g.rename fv (← freshHypName (Name.mkSimple ("h" ++ nm)))
      else if d.userName != `h0 && !(← isProp t) && !t.isFVar then
        -- A heap after a step (a call, a loop): h1, h2, … in order.
        let some _ ← observing? (synthInstance (← mkAppM ``HasWorld #[t])) | return g
        let mut i := 1
        while ((← getLCtx).findFromUserName? (Name.mkSimple s!"h{i}")).isSome do
          i := i + 1
        g.rename fv (Name.mkSimple s!"h{i}")
      else if d.userName.hasMacroScopes then
        let body := t.not?.getD t
        let some (ty, _, rhs) := body.eq? | return g
        if rhs.isAppOfArity ``Option.some 2 && t.not?.isNone then
          return ← g.rename fv (← freshHypName `hsome)
        unless ty.isConstOf ``Bool && (rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false) do return g
        g.rename fv (← freshHypName `hif)
      else return g
  return g

/-- Closes the goal if its small hypotheses contradict each other: a path of
the code whose branch condition is false. It looks only at the hypotheses
with no `∀` and of a small size, in a goal `False` of its own, so a
verification condition with large hypotheses (the heap after many writes,
the contracts of calls) does not make `simp` slow. -/
def prune (g : MVarId) : TacticM Bool := g.withContext do
  let lctx ← getLCtx
  let mut keep := lctx
  let mut erased : FVarIdSet := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let mut dep := t.hasAnyFVar erased.contains
    if d.isLet then
      dep := dep || (← instantiateMVars d.value).hasAnyFVar erased.contains
    let big ← if dep then pure true else do
      if ← isProp t then
        pure (t.isForall || t.sizeWithoutSharing > 200)
      else pure false
    if big then
      keep := keep.erase d.fvarId
      erased := erased.insert d.fvarId
  let m ← mkFreshExprMVarAt keep (← getLocalInstances) (mkConst ``False)
  let tac ← `(tactic| first
    | contradiction
    | (simp_all only [reduceCtorEq, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false,
        not_false_eq_true, Bool.not_eq_true, Bool.not_eq_false, Option.some.injEq, Option.isSome_none,
        Option.isSome_some, ne_eq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not,
        Bool.not_true, Bool.not_false]; done))
  let saved ← saveState
  setGoals [m.mvarId!]
  -- A failure, even a runtime one (the recursion limit), only means that
  -- the path is not pruned.
  let pf ← tryCatchRuntimeEx
    (do
      evalTactic tac
      let pf ← instantiateMVars m
      pure (if (← getUnsolvedGoals).isEmpty && !pf.hasSorry && !pf.hasExprMVar then some pf else none))
    (fun _ => pure none)
  saved.restore (restoreInfo := true)
  let some pf := pf | return false
  g.assign (← mkFalseElim (← g.getType) pf)
  return true

end Go2Lean.Heap

open Lean Elab Tactic Meta in
/-- `go_mem` puts a verification condition of a function in `HeapM` in a
form for a proof (issue #90):

- it substitutes the variables that are equal to a term (`subst_vars`: the
  heap at the call, a pointer that is `some r`), and the addresses that two
  loads of one pointer give (`Heap.substSomes`), and reads each store as
  the field of `Mem` (`heap_simp`);
- it closes the condition if its small hypotheses contradict each other
  (a path whose branch condition is false: `Heap.prune`);
- it names the hypotheses: `hF` is the postcondition of the call of `F`
  (`hF_1` of the next call of `F`), and `hif`, `hif_1`, … are the branch
  conditions, in the order of the code. -/
elab "go_mem" : tactic => do
  replaceMainGoal [← Go2Lean.Heap.substVarEqs (← getMainGoal)]
  evalTactic (← `(tactic| try subst_vars))
  evalTactic (← `(tactic| try simp only [heap_simp, Option.some.injEq, Bool.not_eq_true',
    Bool.not_eq_false', Bool.not_eq_false, Bool.not_eq_true] at *))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| try subst_vars))
  let g ← Go2Lean.Heap.substSomes (← getMainGoal)
  if ← Go2Lean.Heap.prune g then
    replaceMainGoal []
    return
  let g ← Go2Lean.Heap.nameHyps g
  replaceMainGoal [g]
