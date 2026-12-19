/-
Models of the functions of the package `path` (slash-separated paths):
`Join`, `Base`, `Clean`, `Dir`, `IsAbs`, `Split` and `Ext`.

Each is a model of what the Go function computes, on the bytes of the
string, not a translation of its Go source: `Clean` writes to a buffer
through a pointer receiver (`lazybuf`), and `Join` is variadic and uses
`make` with a capacity. The specs are proved here; `run-diff` compares the
models with Go (`examples/stdcalls`).

| Go | Lean |
|---|---|
| `path.Clean(p)` | `Std.pathClean` (`Path.clean`) |
| `path.Join(elem...)` | `Std.pathJoin` (`Path.join`) |
| `path.Split(p)` | `Std.pathSplit` (`Path.split`) |
| `path.Base(p)` | `Std.pathBase` (`Path.base`) |
| `path.Dir(p)` | `Std.pathDir` (`Path.dir`) |
| `path.Ext(p)` | `Std.pathExt` (`Path.ext`) |
| `path.IsAbs(p)` | `Std.pathIsAbs` (`Path.isAbs`) |
-/
import Go2Lean.Strings

open Std.WP

namespace Go2Lean

namespace Path

/-- An element of `l.takeWhile p` satisfies `p`. -/
theorem of_mem_takeWhile {α : Type} {p : α → Bool} {l : List α} {x : α} (h : x ∈ l.takeWhile p) : p x = true :=
  List.all_eq_true.1 List.all_takeWhile x h


/-- The byte '/'. -/
abbrev slash : UInt8 := 47
/-- The byte '.'. -/
abbrev dot : UInt8 := 46

theorem ite_ne_nil (r : List UInt8) : (if r = [] then [dot] else r) ≠ [] := by
  split <;> simp_all

/-- The parts of a path between the '/' bytes: "a//b/" gives
["a", "", "b", ""]. -/
def segs : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: l => if b = slash then [] :: segs l else
      match segs l with
      | s :: ss => (b :: s) :: ss
      | [] => [[b]]

/-- The names that `Clean` keeps, in reverse order, from the parts of a path.
An empty part and "." go away. ".." removes the name before it; at the start
of a rooted path it goes away, and at the start of a path that is not rooted
(or after other "..") it stays. -/
def cleanParts (rooted : Bool) : List (List UInt8) → List (List UInt8) → List (List UInt8)
  | acc, [] => acc
  | acc, p :: ps =>
    if p = [] ∨ p = [dot] then cleanParts rooted acc ps
    else if p = [dot, dot] then
      match acc with
      | q :: acc' => if q = [dot, dot] then cleanParts rooted (p :: acc) ps else cleanParts rooted acc' ps
      | [] => if rooted then cleanParts rooted [] ps else cleanParts rooted [p] ps
    else cleanParts rooted (p :: acc) ps

/-- Go `path.Clean`, on bytes: the shortest path name that is the same path,
"." for an empty path, and "/" for the root. -/
def cleanBytes (l : List UInt8) : List UInt8 :=
  if l = [] then [dot] else
    let rooted := l.head? = some slash
    let body := List.intercalate [slash] (cleanParts rooted [] (segs l)).reverse
    let r := if rooted then slash :: body else body
    if r = [] then [dot] else r

/-- A string from bytes that are not empty. The second branch is for the
type only: Go cannot make a string of 2^63 bytes. -/
def ofBytesNe (l : List UInt8) (d : GoString) : GoString :=
  if l.length < 2 ^ 63 then GoString.ofBytes l else d

/-- "." -/
def dotStr : GoString := GoString.ofBytes [dot]

theorem ofBytesNe_size (l : List UInt8) (d : GoString) (hl : l ≠ []) (hd : 0 < d.size) :
    0 < (ofBytesNe l d).size := by
  unfold ofBytesNe
  split
  · rename_i h
    have := GoString.ofBytes_data h
    have : (GoString.ofBytes l).data.toList.length = l.length := by rw [this]
    simp only [Array.length_toList] at this
    cases l with
    | nil => exact absurd rfl hl
    | cons => simp [GoString.size, this]
  · exact hd

theorem dotStr_size : 0 < dotStr.size := by decide

/-- Go `path.Clean(p)`. -/
def clean (s : GoString) : GoString := ofBytesNe (cleanBytes s.data.toList) dotStr

theorem cleanBytes_ne (l : List UInt8) : cleanBytes l ≠ [] := by
  unfold cleanBytes
  split
  · simp
  · exact ite_ne_nil _

/-- `path.Clean` never gives an empty string. -/
theorem clean_size (s : GoString) : 0 < (clean s).size :=
  ofBytesNe_size _ _ (cleanBytes_ne _) dotStr_size

/-- The length of the part of a path up to and with the last '/' (0 if
there is none). -/
def dirLen (l : List UInt8) : Nat := l.length - (l.reverse.takeWhile (· != slash)).length

/-- Go `path.Split`, on bytes: the directory (up to and with the last '/')
and the file name (after it). -/
def splitBytes (l : List UInt8) : List UInt8 × List UInt8 := (l.take (dirLen l), l.drop (dirLen l))

theorem splitBytes_append (l : List UInt8) : (splitBytes l).1 ++ (splitBytes l).2 = l := by
  simp [splitBytes]

/-- The file name has no '/'. -/
theorem splitBytes_file (l : List UInt8) : slash ∉ (splitBytes l).2 := by
  have h := List.takeWhile_append_dropWhile (p := (· != slash)) (l := l.reverse)
  have hl : l = (l.reverse.dropWhile (· != slash)).reverse ++ (l.reverse.takeWhile (· != slash)).reverse := by
    rw [← List.reverse_append, h, List.reverse_reverse]
  have hk : dirLen l = (l.reverse.dropWhile (· != slash)).length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_reverse] at this
    unfold dirLen; omega
  have hd : l.drop (dirLen l) = (l.reverse.takeWhile (· != slash)).reverse := by
    rw [hk]
    calc l.drop (l.reverse.dropWhile (· != slash)).length
        = ((l.reverse.dropWhile (· != slash)).reverse ++ (l.reverse.takeWhile (· != slash)).reverse).drop
            (l.reverse.dropWhile (· != slash)).length := by rw [← hl]
      _ = (l.reverse.takeWhile (· != slash)).reverse := List.drop_left' (by simp)
  simp only [splitBytes, hd, List.mem_reverse]
  intro hm
  have := of_mem_takeWhile hm
  simp at this

/-- Go `path.Split(p)`. -/
def split (s : GoString) : GoString × GoString :=
  (GoString.ofBytes (splitBytes s.data.toList).1, GoString.ofBytes (splitBytes s.data.toList).2)

theorem split_data (s : GoString) :
    (split s).1.data.toList = (splitBytes s.data.toList).1 ∧ (split s).2.data.toList = (splitBytes s.data.toList).2 := by
  have hs := s.size_lt
  have h := congrArg List.length (splitBytes_append s.data.toList)
  simp only [List.length_append, Array.length_toList] at h
  exact ⟨GoString.ofBytes_data (by omega), GoString.ofBytes_data (by omega)⟩

/-- `path.Split`: the directory and the file make the path, and the file
has no '/'. -/
theorem split_spec (s : GoString) :
    (split s).1.data.toList ++ (split s).2.data.toList = s.data.toList ∧ slash ∉ (split s).2.data.toList := by
  obtain ⟨h1, h2⟩ := split_data s
  rw [h1, h2]
  exact ⟨splitBytes_append _, splitBytes_file _⟩

/-- `path.Split`: the lengths of the directory and the file add up to the
length of the path. -/
theorem split_size (s : GoString) : (split s).1.size + (split s).2.size = s.size := by
  have h := congrArg List.length (split_spec s).1
  simp only [List.length_append, Array.length_toList] at h
  simpa [GoString.size] using h

/-- Go `path.Dir(p)`: `Clean` of the directory of `Split`. -/
def dir (s : GoString) : GoString := clean (split s).1

theorem dir_size (s : GoString) : 0 < (dir s).size := clean_size _

/-- Go `path.IsAbs(p)`. -/
def isAbs (s : GoString) : Bool := s.data.toList.head? == some slash

theorem isAbs_iff (s : GoString) : isAbs s = true ↔ 0 < s.size ∧ s.data[0]! = slash := by
  unfold isAbs GoString.size
  rcases s with ⟨⟨l⟩, h⟩
  cases l <;> simp

/-- `isAbs_iff` in the form of a contract. -/
theorem isAbs_iff_int (s : GoString) :
    isAbs s = true ↔ 0 < (s.data.size : Int) ∧ ((s.data[0]!).toNat : Int) = 47 := by
  rw [isAbs_iff]
  simp only [GoString.size]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by rw [h2]; rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, UInt8.toNat_inj.1 ?_⟩
    simp only [slash, UInt8.reduceToNat]; omega

/-- Go `path.Ext`, on bytes: the suffix from the last '.' of the last
element, or nothing. -/
def extBytes (l : List UInt8) : List UInt8 :=
  let f := l.reverse.takeWhile (· != slash)
  if dot ∈ f then (dot :: (f.takeWhile (· != dot)).reverse) else []

/-- `path.Ext` is empty or starts with '.', and has no '/'. -/
theorem extBytes_spec (l : List UInt8) :
    (extBytes l = [] ∨ (extBytes l).head? = some dot) ∧ slash ∉ extBytes l := by
  unfold extBytes
  simp only
  split
  · refine ⟨Or.inr rfl, ?_⟩
    simp only [List.mem_cons, List.mem_reverse, not_or]
    refine ⟨by decide, fun hm => ?_⟩
    have h2 := of_mem_takeWhile ((List.takeWhile_sublist _).subset hm)
    simp at h2
  · simp

/-- Go `path.Ext(p)`. -/
def ext (s : GoString) : GoString := GoString.ofBytes (extBytes s.data.toList)

/-- `path.Ext` is empty or starts with '.'. -/
theorem ext_spec (s : GoString) : (ext s).size = 0 ∨ (ext s).data[0]! = dot := by
  unfold ext GoString.ofBytes
  split
  · rename_i h
    rcases (extBytes_spec s.data.toList).1 with h0 | h0
    · left; simp [GoString.size, h0]
    · right
      show (extBytes s.data.toList).toArray[0]! = dot
      revert h0
      cases extBytes s.data.toList with
      | nil => simp
      | cons b t => simp
  · left; rfl

/-- Go `path.Base`, on bytes: the last element, after the '/' bytes at the
end go away; "." for an empty path, and "/" for a path of '/' bytes. -/
def baseBytes (l : List UInt8) : List UInt8 :=
  if l = [] then [dot] else
    let t := l.reverse.dropWhile (· == slash)
    let f := (t.takeWhile (· != slash)).reverse
    if f = [] then [slash] else f

theorem baseBytes_ne (l : List UInt8) : baseBytes l ≠ [] := by
  unfold baseBytes
  split
  · simp
  · simp only
    split <;> simp_all

/-- "/" -/
def slashStr : GoString := GoString.ofBytes [slash]

/-- Go `path.Base(p)`. -/
def base (s : GoString) : GoString := ofBytesNe (baseBytes s.data.toList) slashStr

theorem base_size (s : GoString) : 0 < (base s).size :=
  ofBytesNe_size _ _ (baseBytes_ne _) (by decide)

/-- The bytes that `path.Join` gives to `Clean`: the elements from the first
one that is not empty, with '/' between them. -/
def joinBytes (elems : List GoString) : List UInt8 :=
  List.intercalate [slash] ((elems.dropWhile (fun e => e.data.size == 0)).map (·.data.toList))

/-- Go `path.Join(elem...)`: "" if each element is empty, else `Clean` of
the elements with '/' between them. -/
def join (elems : List GoString) : GoString :=
  if elems.all (fun e => e.data.size == 0) then GoString.ofBytes [] else
    ofBytesNe (cleanBytes (joinBytes elems)) dotStr

/-- `path.Join` gives "" if and only if each element is empty. -/
theorem join_size (elems : List GoString) :
    (join elems).size = 0 ↔ ∀ e ∈ elems, e.size = 0 := by
  unfold join
  split
  · rename_i h
    simp only [List.all_eq_true, beq_iff_eq] at h
    simp only [GoString.size] at *
    exact ⟨fun _ => h, fun _ => by decide⟩
  · rename_i h
    simp only [List.all_eq_true, beq_iff_eq, Classical.not_forall] at h
    obtain ⟨e, he, hne⟩ := h
    have := ofBytesNe_size (cleanBytes (joinBytes elems)) dotStr (cleanBytes_ne _) dotStr_size
    constructor
    · intro h0; omega
    · intro hall; exact absurd (hall e he) hne

end Path

namespace Std

/-- Go `path.Clean(p)`. -/
def pathClean (s : GoString) : GoM GoString := pure (Path.clean s)

@[spec] theorem pathClean_spec (s : GoString) :
    ⦃ True ⦄ pathClean s ⦃ fun r => r = Path.clean s ⦄ := by
  vcgen [pathClean]

/-- Go `path.Join(elem...)`. -/
def pathJoin (elems : Slice GoString) : GoM GoString := pure (Path.join elems.data.toList)

@[spec] theorem pathJoin_spec (elems : Slice GoString) :
    ⦃ True ⦄ pathJoin elems ⦃ fun r => r = Path.join elems.data.toList ⦄ := by
  vcgen [pathJoin]

/-- Go `path.Split(p)`. -/
def pathSplit (s : GoString) : GoM (GoString × GoString) := pure (Path.split s)

@[spec] theorem pathSplit_spec (s : GoString) :
    ⦃ True ⦄ pathSplit s ⦃ fun r => r = Path.split s ⦄ := by
  vcgen [pathSplit]

/-- Go `path.Base(p)`. -/
def pathBase (s : GoString) : GoM GoString := pure (Path.base s)

@[spec] theorem pathBase_spec (s : GoString) :
    ⦃ True ⦄ pathBase s ⦃ fun r => r = Path.base s ⦄ := by
  vcgen [pathBase]

/-- Go `path.Dir(p)`. -/
def pathDir (s : GoString) : GoM GoString := pure (Path.dir s)

@[spec] theorem pathDir_spec (s : GoString) :
    ⦃ True ⦄ pathDir s ⦃ fun r => r = Path.dir s ⦄ := by
  vcgen [pathDir]

/-- Go `path.Ext(p)`. -/
def pathExt (s : GoString) : GoM GoString := pure (Path.ext s)

@[spec] theorem pathExt_spec (s : GoString) :
    ⦃ True ⦄ pathExt s ⦃ fun r => r = Path.ext s ⦄ := by
  vcgen [pathExt]

/-- Go `path.IsAbs(p)`. -/
def pathIsAbs (s : GoString) : GoM Bool := pure (Path.isAbs s)

@[spec] theorem pathIsAbs_spec (s : GoString) :
    ⦃ True ⦄ pathIsAbs s ⦃ fun r => r = Path.isAbs s ⦄ := by
  vcgen [pathIsAbs]

/-- Go `filepath.ToSlash(p)` and `filepath.FromSlash(p)` where the separator
is `/`: the path. The other `filepath` functions are the `path` ones there. -/
def filepathSlash (s : GoString) : GoM GoString := pure s

@[spec] theorem filepathSlash_spec (s : GoString) :
    ⦃ True ⦄ filepathSlash s ⦃ fun r => r = s ⦄ := by
  vcgen [filepathSlash]

end Std

end Go2Lean
