package diff

import (
	"bytes"
	"crypto/md5"
	"crypto/sha1"
	"fmt"
	"hash"
	"math/rand"
	"strings"
	"testing"
)

// TestHashState compares interface observations only. Digest bytes are never
// exported or compared between Go and Lean. The equalities below concern
// repeated observations of the same state within each implementation.
func TestHashState(t *testing.T) {
	t.Parallel()
	if _, err := md5.New().Write(nil); err != nil {
		if strings.Contains(err.Error(), "FIPS 140-only") {
			t.Skip("standard hashes unavailable in FIPS-only mode")
		}
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.HashState
open Go2Lean

def observe (i : Nat) (newHash : GoM HashState) (a b dst : Slice UInt8) : IO Unit := do
  let .ok h := newHash | throw (IO.userError "New")
  let .ok size := Std.hashSize h | throw (IO.userError "Size")
  let .ok blockSize := Std.hashBlockSize h | throw (IO.userError "BlockSize")
  let .ok initial := Std.hashSum h default | throw (IO.userError "initial Sum")
  let .ok (n, e, h) := Std.hashWrite h a | throw (IO.userError "first Write")
  let .ok first := Std.hashSum h default | throw (IO.userError "Sum")
  let .ok withDst := Std.hashSum h dst | throw (IO.userError "Sum with destination")
  let .ok (m, f, h) := Std.hashWrite h b | throw (IO.userError "second Write")
  let .ok second := Std.hashSum h default | throw (IO.userError "Sum after Write")
  let .ok h := Std.hashReset h | throw (IO.userError "Reset")
  let .ok reset := Std.hashSum h default | throw (IO.userError "Sum after Reset")
  let .ok size' := Std.hashSize h | throw (IO.userError "Size after Reset")
  let .ok blockSize' := Std.hashBlockSize h | throw (IO.userError "BlockSize after Reset")
  let .ok ab := a.pushAll b | throw (IO.userError "test input")
  let .ok (k, g, h) := Std.hashWrite h ab | throw (IO.userError "combined Write")
  let .ok combined := Std.hashSum h default | throw (IO.userError "combined Sum")
  let keep := withDst.data.toList.take dst.size == dst.data.toList
  let same := withDst.data.toList.drop dst.size == first.data.toList
  IO.println s!"RESULT {i} {size} {blockSize} {initial.size} {n} {e.isNone} {first.size} {withDst.size} {keep} {same} {m} {f.isNone} {second.size} {reset == initial} {size'} {blockSize'} {k} {g.isNone} {combined == second}"

def main : IO Unit := do
`)
	lit := func(b []byte) string { return "(Slice.ofList " + strings.ReplaceAll(fmt.Sprint(b), " ", ", ") + ")" }
	var want []string
	check := func(a, b, dst []byte) {
		for _, alg := range []struct {
			name    string
			newHash func() hash.Hash
		}{{"md5New", md5.New}, {"sha1New", sha1.New}} {
			fmt.Fprintf(&src, "  observe %d Std.%s %s %s %s\n", len(want), alg.name, lit(a), lit(b), lit(dst))
			h := alg.newHash()
			size, blockSize := h.Size(), h.BlockSize()
			initial := h.Sum(nil)
			n, e := h.Write(a)
			first := h.Sum(nil)
			withDst := h.Sum(bytes.Clone(dst))
			keep := bytes.Equal(withDst[:len(dst)], dst)
			same := bytes.Equal(withDst[len(dst):], first)
			m, f := h.Write(b)
			second := h.Sum(nil)
			h.Reset()
			reset := h.Sum(nil)
			size2, blockSize2 := h.Size(), h.BlockSize()
			k, g := h.Write(append(bytes.Clone(a), b...))
			combined := h.Sum(nil)
			want = append(want, strings.TrimSpace(fmt.Sprintln(size, blockSize, len(initial), n, e == nil, len(first), len(withDst), keep, same, m, f == nil, len(second), bytes.Equal(reset, initial), size2, blockSize2, k, g == nil, bytes.Equal(combined, second))))
		}
	}
	check(nil, nil, nil)
	check([]byte{0xff, 0}, nil, []byte{0, 0xff, 0})
	rng := rand.New(rand.NewSource(554))
	random := func(n int) []byte { b := make([]byte, n); rng.Read(b); return b }
	for _, n := range []int{0, 1, 15, 16, 20, 63, 64, 65, 127, 128, 129} {
		check(random(16), random(n), random(rng.Intn(8)))
	}
	got, trace, err := runLean(needLean(t), src.String())
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(trace, "GO2LEAN-PLACEHOLDER hashDigest") {
		t.Fatalf("Sum did not report its opaque digest: %q", trace)
	}
	if len(got) != len(want) {
		t.Fatalf("got %d results, want %d", len(got), len(want))
	}
	for i, v := range want {
		if got[i] != v {
			t.Fatalf("case %d: Go %q Lean %q", i, v, got[i])
		}
	}
}
