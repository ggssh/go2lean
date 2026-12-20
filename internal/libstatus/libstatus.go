// Package libstatus is the registry of the status of each standard library
// declaration that go2lean knows (issue #304): the file status.tsv says, for
// a public Go declaration, whether its Lean model is exact, an assumption or a
// havoc, whether it is rejected, or whether only a library helper exists and
// the translator does not dispatch to it yet. cmd/stdinventory measures it,
// go2lean needs reports the models that a program reaches by fidelity, and
// lean/scripts/CheckAxioms.lean lists the models that a proof reaches.
package libstatus

import (
	_ "embed"
	"fmt"
	"strings"
)

// TSV is status.tsv: lines of key, status, fidelity, model and reason,
// separated by tabs. A line that starts with # is a comment.
//
//go:embed status.tsv
var TSV []byte

// Fidelity values.
const (
	Exact      = "exact"
	Assumption = "assumption" // one of the behaviours that Go permits, or a bound
	Havoc      = "havoc"      // any value of the type: the model does not know it
	Rejected   = "rejected"   // not modelled
	Unreviewed = "unreviewed" // a library helper with no dispatch (status "not yet")
)

// Status values.
const (
	Translated = "translated"
	Modelled   = "modelled"
	NotYet     = "not yet" // a helper exists in the library, but the translator does not use it
)

// A Row is one declaration of the registry.
type Row struct {
	// Key is the import path, the receiver if any, and the name: "bytes.Buffer.Grow".
	Key      string
	Status   string
	Fidelity string
	// File and Symbol are the model: Lean/Go2Lean/<File> declares Symbol. A
	// rejected declaration has none.
	File, Symbol string
	// Reason is the restriction or the remaining review.
	Reason string
}

// Pending tells if the library has a helper that no translation uses yet
// (status "not yet"): it is not a supported call.
func (r Row) Pending() bool { return r.Status == NotYet }

// Parse reads the lines of a registry.
func Parse(data []byte) ([]Row, error) {
	var rows []Row
	for i, line := range strings.Split(string(data), "\n") {
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		f := strings.Split(line, "\t")
		if len(f) != 5 {
			return nil, fmt.Errorf("status.tsv line %d: %d fields, want 5", i+1, len(f))
		}
		r := Row{Key: f[0], Status: f[1], Fidelity: f[2], Reason: f[4]}
		if f[3] != "" {
			file, sym, ok := strings.Cut(f[3], ":")
			if !ok {
				return nil, fmt.Errorf("status.tsv line %d: model %q is not file:symbol", i+1, f[3])
			}
			r.File, r.Symbol = file, sym
		}
		rows = append(rows, r)
	}
	return rows, nil
}

// Rows are the rows of the embedded registry.
func Rows() ([]Row, error) { return Parse(TSV) }
