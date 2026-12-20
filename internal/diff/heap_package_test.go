package diff

import (
	"fmt"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestHeapPackage is a handwritten caller of the generated stack package.
// Check references, unrelated stores, the world and panic propagation.
func TestHeapPackage(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("..", "..", "examples", "stack"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	src := res.Gen + fmt.Sprintf(`
set_option experimental.vcgen true
namespace %[1]s

-- One copy of each imported store. The caller has its own unrelated state.
structure Caller where
  world : World := {}
  nodes : Store Node := default
  stacks : Store Stack := default
  saved : Store Int64 := default

instance : HasWorld Caller := ⟨Caller.world, fun h w => { h with world := w }, fun _ _ => rfl⟩

def imported : Heap.Package Caller Mem where
  get h := { world := h.world, heapNode := h.nodes, heapStack := h.stacks }
  put h t := { h with world := t.world, nodes := t.heapNode, stacks := t.heapStack }
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl
  world_get _ := rfl

-- The caller retains the address from New and observes Push on the same stack.
def useStack (v : Int64) : HeapM Caller Int64 := do
  let s ← Heap.liftPackage imported New
  Heap.liftPackage imported (Stack.Push s v)
  Heap.liftPackage imported (Stack.Pop s)

example (v : Int64) : (useStack v).run' {} = .ok v := by rfl

example (x : HeapM Mem Unit) (h h' : Caller)
    (hr : (Heap.liftPackage imported x).run h = .ok ((), h')) :
    h'.saved = h.saved :=
  Heap.liftPackage_frame imported x Caller.saved (fun _ _ => rfl) hr

-- vcgen sees the call's frame, even though it allocates a Stack.
example (h0 : Caller) :
    ⦃ fun h => h = h0 ⦄ Heap.liftPackage imported New
    ⦃ fun s h => s ≠ none ∧ h.saved = h0.saved ⦄ := by
  vcgen [New]
  all_goals simp_all [imported]

-- Input ticks and error results cross package boundaries.
def ticks : HeapM Caller (Nat × Nat × Nat) := do
  let a ← World.fresh
  let b ← Heap.liftPackage imported (World.fresh : HeapM Mem Nat)
  let c ← World.fresh
  return (a, b, c)

example (h : Caller) :
    ticks.run h = .ok ((h.world.tick, h.world.tick + 1, h.world.tick + 2),
      { h with world := { tick := h.world.tick + 3 } }) := by rfl

example (h : Caller) :
    (Heap.liftPackage imported (Stack.Pop none)).run h =
      .error (.panic "invalid memory address or nil pointer dereference") := by rfl

end %[1]s
`, res.Namespace)
	if out, err := runLeanFile(lean, src, false); err != nil {
		t.Fatalf("calling stack through its package projection: %v\n%s", err, out)
	}
}
