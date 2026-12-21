package translate

import (
	"strings"
	"testing"
)

func TestPointerArrayCopyGuards(t *testing.T) {
	tests := []struct {
		name, src, diagnostic string
	}{
		{"pointer part", `
			func Copy(p *[2]byte, b []byte) { copy(p[1:], b) }
		`, "behind a pointer"},
		{"field part", `
			type Record struct { A [2]byte }
			func Copy(p *Record, b []byte) { copy(p.A[:1], b) }
		`, "behind a pointer"},
		{"package pointer", `
			var data = &[2]byte{}
			func Copy(b []byte) { copy(data[:], b) }
		`, "behind a pointer"},
		{"package field", `
			type Record struct { A [2]byte }
			var data = &Record{}
			func Copy(b []byte) { copy(data.A[:], b) }
		`, "behind a pointer"},
		{"local points into package", `
			var data [2]byte
			func Copy(b []byte) { p := &data; copy(p[:], b) }
		`, "the address of a package-level variable"},
		{"source can call code", `
			func Source() []byte { return []byte{1} }
			func Copy(p *[2]byte) { copy(p[:], Source()) }
		`, "behind a pointer"},
		{"borrowed array view", `
			type ID [2]byte
			func (id *ID) Copy(src []byte) int { return copy(id[:], src) }
			func Read() byte {
				a := ID{1, 2}
				s := a[:]
				a.Copy([]byte{8})
				return s[0]
			}
		`, "the copy and the slice share memory"},
		{"pointer array view", `
			type ID [2]byte
			func (id *ID) Copy(src []byte) int { return copy(id[:], src) }
			func Read(a *ID) byte {
				s := (*a)[:]
				a.Copy([]byte{8})
				return s[0]
			}
		`, "the copy and the slice share memory"},
		{"borrowed field view", `
			type Record struct { A [2]byte }
			func (r *Record) Copy(src []byte) int { return copy(r.A[:], src) }
			func Read(r Record) byte {
				s := r.A[:]
				r.Copy([]byte{8})
				return s[0]
			}
		`, "the copy and the slice share memory"},
		{"transitive write", `
			type ID [2]byte
			func Copy(id *ID, src []byte) { copy(id[:], src) }
			func Forward(id *ID, src []byte) { Copy(id, src) }
			func Read() byte {
				id := ID{1, 2}
				s := id[:]
				Forward(&id, []byte{8})
				return s[0]
			}
		`, "the copy and the slice share memory"},
		{"overlapping arguments", `
			type ID [2]byte
			func Copy(id *ID, src []byte) { copy(id[:], src) }
			func Read() byte {
				id := ID{1, 2}
				Copy(&id, id[:])
				return id[0]
			}
		`, "the copy and the slice share memory"},
		{"closure write", `
			type ID [2]byte
			func Copy(id *ID, src []byte) { copy(id[:], src) }
			func Read() byte {
				id := ID{1, 2}
				s := id[:]
				(func() { Copy(&id, []byte{8}) })()
				return s[0]
			}
		`, "the copy and the slice share memory"},
		{"direct array write", `
			func Read() byte {
				a := [2]byte{1, 2}
				s := a[:]
				a[0] = 8
				return s[0]
			}
		`, "the copy and the slice share memory"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\n" + tc.src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
				t.Fatalf("want %q, got %v", tc.diagnostic, err)
			}
		})
	}
}
