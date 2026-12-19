package diff

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// refuteOld proves that the old Port.Unstring does not satisfy its contract:
// on ":8080" it returns no error, but decimal("") is -1, not from 0 to 65535.
const refuteOld = `
/-- The contract of the old Unstring is false: ":8080" is a counterexample. -/
theorem Port.Unstring.refuted : ¬ Port.Unstring.spec := by
  intro h
  have ⟨r, hr, hq⟩ := GoM.ok_of_triple (h (some default) (GoString.ofList [58, 56, 48, 56, 48]))
    ⟨by simp, by decide⟩
  -- The model computes: no error, and container port 0.
  have hrun : (match Port.Unstring (some default) (GoString.ofList [58, 56, 48, 56, 48]) with
      | .ok r => (r.1.isNone, (r.2.getD default).ContainerPort.toNat)
      | .error _ => (false, 1)) = (true, 0) := by decide
  -- The contract wants container port decimal("") = -1.
  have hd : Strconv.decimal ((Strings.splitSlice (GoString.ofList [58, 56, 48, 56, 48])
      (GoString.ofList [58])).at! (Int.toNat 0)) = -1 := by decide
  rw [hr] at hrun
  obtain ⟨res, p'⟩ := r
  simp only [Prod.mk.injEq, Option.isNone_iff_eq_none] at hrun
  have := hq.2.2.1 hrun.1
  rw [hrun.2, hd] at this
  omega
`

// TestOldUnstringRefuted is the regression test of the bug that Kit fixed
// in Port.Unstring: the Lean kernel proves that the model of the old code
// (testdata/portold) does not satisfy the contract of examples/port.
func TestOldUnstringRefuted(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	res, err := translate.Dir(filepath.Join("testdata", "portold"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	end := "end " + res.Namespace
	src := strings.TrimSuffix(strings.TrimSpace(res.Gen), end) + refuteOld + "\n" + end + "\n"
	file := filepath.Join(t.TempDir(), "Refute.lean")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = lean
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lean: %v\n%s", err, out)
	}
}
