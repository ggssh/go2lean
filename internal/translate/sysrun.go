package translate

import (
	"go/ast"
	"go/types"
	"slices"
	"sort"
)

// What the differential test of concurrent programs (internal/diff,
// systems.go) needs to run a //lean:system function in Go, and to compare
// the values of its variables with those of the model.

// SystemRun is a //lean:system function.
type SystemRun struct {
	Name string // the Go name
	Lean string // the Lean name: Lean.system is the state machine
	// Files are the Go files with the functions of the system.
	Files []string
	// Bodies are the bodies of the functions of the system.
	Bodies []SystemBody
	// Ends are the points where the function returns.
	Ends []SystemEnd
	// Strings gives the number of each string of the package in the model.
	Strings map[string]int
}

// SystemBody is the body of a function: a Go file, and the offsets of the
// braces.
type SystemBody struct {
	File     string
	From, To int
}

// SystemEnd is a return of the //lean:system function (or the end of its
// body): a position in a Go file, and the variables that have a value there.
type SystemEnd struct {
	File   string
	Offset int
	Vars   []SystemVar
}

// SystemVar is a variable of the //lean:system function, and the local that
// has its value in the model. For a variable that is shared memory (Cell) it
// has the address of the cell.
type SystemVar struct {
	Name string
	Slot int
	Cell bool
}

// systemRun gives the SystemRun of the system that starts at entry. sf is the
// translation of entry, and order the functions of the system.
func (t *translator) systemRun(entry *ast.FuncDecl, sf *sysFunc, order []*ast.FuncDecl) SystemRun {
	run := SystemRun{Name: entry.Name.Name, Lean: leanName(entry.Name.Name)}
	files := map[string]bool{}
	for _, fd := range order {
		if name := t.fset.PositionFor(fd.Body.Pos(), false).Filename; !files[name] {
			files[name] = true
			run.Files = append(run.Files, name)
		}
		from, to := t.fset.PositionFor(fd.Body.Lbrace, false), t.fset.PositionFor(fd.Body.Rbrace, false)
		run.Bodies = append(run.Bodies, SystemBody{File: from.Filename, From: from.Offset, To: to.Offset})
	}
	// A deferred call runs after the point where Go reads the variables: the
	// other goroutines can change shared memory in between.
	deferred := false
	add := func(at ast.Node, pos int, file string) {
		end := SystemEnd{File: file, Offset: pos}
		for obj, slot := range sf.locals {
			v, ok := obj.(*types.Var)
			if !ok || v.Name() == "" || v.Name() == "_" {
				continue
			}
			// The name must be this variable at the point.
			scope := t.pkg.Scope().Innermost(at.Pos())
			if scope == nil {
				continue
			}
			if _, found := scope.LookupParent(v.Name(), at.Pos()); found != obj {
				continue
			}
			switch {
			case sf.isCell(obj):
				if deferred || !sysIntBool(obj.Type()) {
					continue
				}
				end.Vars = append(end.Vars, SystemVar{Name: v.Name(), Slot: slot, Cell: true})
			case !sf.flat(obj) && sf.kind(obj.Type()) == "" && sysPrints(obj.Type()):
				end.Vars = append(end.Vars, SystemVar{Name: v.Name(), Slot: slot})
			}
		}
		sort.Slice(end.Vars, func(i, j int) bool { return end.Vars[i].Slot < end.Vars[j].Slot })
		run.Ends = append(run.Ends, end)
	}
	// If the program calls or starts the function again, its end is not always
	// the end of main.
	for _, fd := range order {
		if slices.Contains(t.sysCallees(fd, t.sysByObj), entry) {
			return run
		}
	}
	var returns []*ast.ReturnStmt
	ast.Inspect(entry.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			deferred = true
		case *ast.ReturnStmt:
			returns = append(returns, n)
		}
		return true
	})
	for _, r := range returns {
		p := t.fset.PositionFor(r.Pos(), false)
		add(r, p.Offset, p.Filename)
	}
	p := t.fset.PositionFor(entry.Body.Rbrace, false)
	add(&ast.Ident{NamePos: entry.Body.Rbrace}, p.Offset, p.Filename)
	return run
}

// sysPrints says that the values of the type have no channel and no pointer
// in them: the model has numbers for these.
func sysPrints(ty types.Type) bool {
	if !sysVal(ty) {
		return false
	}
	switch u := types.Unalias(ty).Underlying().(type) {
	case *types.Chan:
		return false
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !sysPrints(u.Field(i).Type()) {
				return false
			}
		}
	case *types.Array:
		return sysPrints(u.Elem())
	case *types.Slice:
		return sysPrints(u.Elem())
	case *types.Map:
		return sysPrints(u.Elem())
	}
	return true
}
