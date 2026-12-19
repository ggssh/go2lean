// Package mutate makes mutants of Go functions: copies of the source with
// one small change each, such as < for <=.
//
// go2lean mutate uses them to measure the strength of a contract (issue
// #186): a mutant that does something else than the function, and whose
// model still meets the contract, shows what the contract does not say.
//
// A mutant is an edit of the text of the file, not a printed syntax tree.
// So the comments (the //lean: contracts and invariants) stay where they
// are, and each line keeps its number.
package mutate

import (
	"fmt"
	"go/ast"
	"go/token"
	"sort"
	"strings"
)

// The kinds of mutant.
const (
	Compare   = "compare" // < for <=, > for >=, == for !=, and the reverse
	Arith     = "arith"   // + for -, and the reverse (also += and ++)
	Logic     = "logic"   // && for ||, and the reverse
	Index     = "index"   // a[i] for a[i+1], and the reverse
	Negate    = "negate"  // if c for if !(c)
	Delete    = "delete"  // a statement less
	ZeroValue = "zero"    // a result of a return is the zero value
)

// A Mutant is one change of a function.
type Mutant struct {
	Kind string
	// Pos is the position of the change.
	Pos token.Position
	// Desc says what changed: "`r <= n` becomes `r < n`".
	Desc string
	// Src is the content of the file with the change.
	Src []byte
}

// edit replaces src[start:end] with text.
type edit struct {
	start, end int
	text       string
}

type site struct {
	kind string
	pos  token.Pos
	edit edit
	// from and to are the offsets of the text that the description shows.
	from, to int
	deleted  bool
}

// Func gives the mutants of the function fd of a file, whose content is
// src. Some of them do not compile (- on two strings, a variable that is
// not used after a statement is gone): the caller type-checks each. They
// are in the order of the source.
func Func(fset *token.FileSet, src []byte, fd *ast.FuncDecl) []Mutant {
	if fd.Body == nil {
		return nil
	}
	f := &finder{fset: fset, src: src, base: fset.File(fd.Pos()).Base()}
	f.results(fd.Type)
	f.walk(fd)
	sort.SliceStable(f.sites, func(i, j int) bool { return f.sites[i].pos < f.sites[j].pos })
	var out []Mutant
	for _, s := range f.sites {
		mutated := string(src[:s.edit.start]) + s.edit.text + string(src[s.edit.end:])
		before := show(string(src[s.from:s.to]))
		desc := fmt.Sprintf("`%s` is deleted", before)
		if !s.deleted {
			after := show(mutated[s.from : s.to+len(s.edit.text)-(s.edit.end-s.edit.start)])
			desc = fmt.Sprintf("`%s` becomes `%s`", before, after)
		}
		out = append(out, Mutant{Kind: s.kind, Pos: fset.Position(s.pos), Desc: desc, Src: []byte(mutated)})
	}
	return out
}

// show gives source text on one line, and not too long.
func show(s string) string {
	s = strings.Join(strings.Fields(s), " ")
	const max = 70
	if r := []rune(s); len(r) > max {
		s = string(r[:max-1]) + "…"
	}
	return s
}

type finder struct {
	fset  *token.FileSet
	src   []byte
	base  int
	sites []site
	// zeros are the zero values of the results of the function (and of the
	// function literal, inside one), as Go text.
	zeros []string
}

func (f *finder) off(p token.Pos) int { return int(p) - f.base }

func (f *finder) text(n ast.Node) string { return string(f.src[f.off(n.Pos()):f.off(n.End())]) }

// results sets the zero values of the results of a function type.
func (f *finder) results(ft *ast.FuncType) {
	f.zeros = nil
	if ft.Results == nil {
		return
	}
	for _, field := range ft.Results.List {
		n := len(field.Names)
		if n == 0 {
			n = 1
		}
		for i := 0; i < n; i++ {
			f.zeros = append(f.zeros, f.zero(field.Type))
		}
	}
}

// zero gives the zero value of a type, as Go text. For a type that is not
// built in, it is *new(T): the syntax does not tell what T is.
func (f *finder) zero(t ast.Expr) string {
	switch t := t.(type) {
	case *ast.Ident:
		switch t.Name {
		case "bool":
			return "false"
		case "string":
			return `""`
		case "int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64",
			"uintptr", "byte", "rune", "float32", "float64":
			return "0"
		case "error", "any":
			return "nil"
		}
	case *ast.StarExpr, *ast.MapType, *ast.ChanType, *ast.FuncType, *ast.InterfaceType:
		return "nil"
	case *ast.ArrayType:
		if t.Len == nil {
			return "nil"
		}
	}
	return "*new(" + f.text(t) + ")"
}

var swaps = map[token.Token]struct {
	kind string
	to   token.Token
}{
	token.LSS: {Compare, token.LEQ}, token.LEQ: {Compare, token.LSS},
	token.GTR: {Compare, token.GEQ}, token.GEQ: {Compare, token.GTR},
	token.EQL: {Compare, token.NEQ}, token.NEQ: {Compare, token.EQL},
	token.ADD: {Arith, token.SUB}, token.SUB: {Arith, token.ADD},
	token.ADD_ASSIGN: {Arith, token.SUB_ASSIGN}, token.SUB_ASSIGN: {Arith, token.ADD_ASSIGN},
	token.INC: {Arith, token.DEC}, token.DEC: {Arith, token.INC},
	token.LAND: {Logic, token.LOR}, token.LOR: {Logic, token.LAND},
}

// swap adds the mutant that replaces the operator tok at pos; n is the node
// that the description shows.
func (f *finder) swap(tok token.Token, pos token.Pos, n ast.Node) {
	s, ok := swaps[tok]
	if !ok {
		return
	}
	o := f.off(pos)
	f.sites = append(f.sites, site{kind: s.kind, pos: pos, edit: edit{o, o + len(tok.String()), s.to.String()},
		from: f.off(n.Pos()), to: f.off(n.End())})
}

func (f *finder) walk(root ast.Node) {
	ast.Inspect(root, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			// The returns of a function literal give its results.
			outer := f.zeros
			f.results(n.Type)
			f.walk(n.Body)
			f.zeros = outer
			return false
		case *ast.BinaryExpr:
			f.swap(n.Op, n.OpPos, n)
		case *ast.AssignStmt:
			f.swap(n.Tok, n.TokPos, n)
		case *ast.IncDecStmt:
			f.swap(n.Tok, n.TokPos, n)
		case *ast.IndexExpr:
			f.index(n)
		case *ast.IfStmt:
			c := n.Cond
			f.sites = append(f.sites, site{kind: Negate, pos: c.Pos(),
				edit: edit{f.off(c.Pos()), f.off(c.End()), "!(" + f.text(c) + ")"},
				from: f.off(n.Pos()), to: f.off(c.End())})
		case *ast.BlockStmt:
			f.deletes(n.List)
		case *ast.CaseClause:
			f.deletes(n.Body)
		case *ast.CommClause:
			f.deletes(n.Body)
		case *ast.ReturnStmt:
			f.returns(n)
		}
		return true
	})
}

// index adds the mutant of an index: a[i+1] and a[i-1] become a[i], and
// another a[i] becomes a[i+1].
func (f *finder) index(n *ast.IndexExpr) {
	i := n.Index
	to := f.text(i) + "+1"
	switch i := i.(type) {
	case *ast.BinaryExpr:
		lit, ok := i.Y.(*ast.BasicLit)
		if ok && lit.Value == "1" && (i.Op == token.ADD || i.Op == token.SUB) {
			to = f.text(i.X)
		} else {
			to = "(" + f.text(i) + ")+1"
		}
	case *ast.BasicLit:
		if i.Kind != token.INT {
			return // a map key
		}
	}
	f.sites = append(f.sites, site{kind: Index, pos: i.Pos(),
		edit: edit{f.off(i.Pos()), f.off(i.End()), to}, from: f.off(n.Pos()), to: f.off(n.End())})
}

// deletes adds the mutant that deletes each statement of a list that only
// has an effect: an assignment, a call, a branch. Spaces take its place, so
// that the lines keep their numbers.
func (f *finder) deletes(list []ast.Stmt) {
	for _, s := range list {
		switch s := s.(type) {
		case *ast.AssignStmt:
			if s.Tok == token.DEFINE {
				continue // the variable would not be declared
			}
		case *ast.ExprStmt, *ast.IncDecStmt, *ast.BranchStmt, *ast.DeferStmt, *ast.GoStmt, *ast.SendStmt:
		case *ast.IfStmt:
			if s.Else != nil {
				continue
			}
		default:
			continue
		}
		from, to := f.off(s.Pos()), f.off(s.End())
		blank := append([]byte(nil), f.src[from:to]...)
		for i, c := range blank {
			if c != '\n' && c != '\r' {
				blank[i] = ' '
			}
		}
		f.sites = append(f.sites, site{kind: Delete, pos: s.Pos(), edit: edit{from, to, string(blank)},
			from: from, to: to, deleted: true})
	}
}

// returns adds, for each result of a return that is not the zero value, the
// mutant that returns the zero value.
func (f *finder) returns(n *ast.ReturnStmt) {
	if len(n.Results) != len(f.zeros) {
		return // no results, or the results of one call
	}
	for i, r := range n.Results {
		z := f.zeros[i]
		if got := f.text(r); got == z || (z == "0" && (got == "0.0" || got == "0x0")) {
			continue
		}
		f.sites = append(f.sites, site{kind: ZeroValue, pos: r.Pos(),
			edit: edit{f.off(r.Pos()), f.off(r.End()), z}, from: f.off(n.Pos()), to: f.off(n.End())})
	}
}

// Spread gives the mutants in an order that takes one of each kind in turn,
// so that the first n of them are of as many kinds as they can be.
func Spread(ms []Mutant) []Mutant {
	var kinds []string
	by := map[string][]Mutant{}
	for _, m := range ms {
		if _, ok := by[m.Kind]; !ok {
			kinds = append(kinds, m.Kind)
		}
		by[m.Kind] = append(by[m.Kind], m)
	}
	out := make([]Mutant, 0, len(ms))
	for len(out) < len(ms) {
		for _, k := range kinds {
			if len(by[k]) > 0 {
				out = append(out, by[k][0])
				by[k] = by[k][1:]
			}
		}
	}
	return out
}
