package diff

import (
	"fmt"
	"go/types"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// Initial heaps for functions with pointer arguments (issue #327).
//
// A pointer to a type marked //lean:heap is an address in the heap of the
// model. A function that takes one reads and writes nodes that the caller
// made, so run-diff and refute must make a heap before the call: a graph of
// nodes, with nil pointers, two arguments that point to the same node (an
// alias), and a node that two others point to (a shared tail). Go gets the
// same graph as &T{…} values, and the model as the stores of Mem.
//
// What the graph can be, so that every case is one the model models:
//
//   - A node points only to nodes made before it, or to nil. So a graph
//     has no cycle, no back pointer (the prev of a doubly linked list) and
//     no self loop: contracts about lists (reach, length, a loop that walks
//     with //lean:decreases length(p)) assume a chain ends in nil, and a
//     walk of a cycle would not end in the model. A function that makes a
//     cycle itself runs (see testdata/heap): its cycle is the model's.
//   - Every pointer is nil or the address of a node of the graph, which
//     the store has: a pointer to an address that is not in use is not a
//     state of any Go program.
//   - A field that is a slice of pointers to marked types ([]*Node, an owned
//     slice: no other node or argument shares its memory) is made from
//     earlier nodes, nil, and shared nodes, so a node can be in the slice
//     of one node and also be the Next of another; the same rule holds for
//     its elements, so there is no cycle.
//   - A type whose fields the test cannot make or print (a map of
//     pointers, an array of pointers, a float, a named type with its own String method) is not
//     made: the function is skipped, with the reason (heapInputWhy).
//
// After the call both sides print the result and then the nodes that the
// pointer arguments reach, numbered in the order that a walk first sees them
// (T#0{…}, T#1{…}; T#0 again for a node seen twice), so a write that the
// model loses, or a node that Go shares and the model copies, shows as a
// difference.

// A heapCell is a node of the initial heap.
type heapCell struct {
	typ    *types.Named
	fields []heapField
}

// A heapField is a field of a node: a scalar, or a pointer to a node of the
// graph (ref is its index) or nil (ref is -1), or a slice of such pointers
// (slice is set, val is the slice, and elems are the node of each element, or
// -1 for nil).
type heapField struct {
	val   value
	ptr   bool
	ref   int
	slice bool
	elems []int
}

// heapSliceElem gives the marked type if t is a slice of pointers to it
// ([]*Node), and nil otherwise.
func heapSliceElem(t types.Type) *types.Named {
	if sl, ok := types.Unalias(t).Underlying().(*types.Slice); ok {
		return translate.HeapPtrElem(sl.Elem())
	}
	return nil
}

// ptrSlice makes the slice of type t whose elements are the nodes idx (-1 for
// nil).
func (s *heapScenario) ptrSlice(t types.Type, idx []int) value {
	n := heapSliceElem(t)
	var es []value
	for _, i := range idx {
		es = append(es, s.ptr(n, i))
	}
	v := sliceValue(t, es)
	v.ptrSlice, v.cells = true, idx
	return v
}

// A heapScenario is the initial heap of one call: its nodes, in the order of
// their allocation.
type heapScenario struct {
	cells []heapCell
	// lit tells how the model names a node: with the Lean literal of its
	// address (refute: the theorem and the run use a closed term), or with
	// the variable that Heap.new gave it (run-diff).
	lit bool
}

// maxHeapCells is the number of nodes of a generated heap.
const maxHeapCells = 6

// typeName gives the name of a type in the sources of the test.
func typeName(n *types.Named) string { return types.TypeString(n, qualifier) }

// addr gives the address of cell i in the store of its type: the number of
// cells of that type before it, as Heap.new gives them.
func (s *heapScenario) addr(i int) int {
	n := 0
	for j := 0; j < i; j++ {
		if s.cells[j].typ.Obj() == s.cells[i].typ.Obj() {
			n++
		}
	}
	return n
}

// ptr gives the pointer to cell i (or nil, if i < 0) as an input of type
// *typ.
func (s *heapScenario) ptr(typ *types.Named, i int) value {
	tn := typeName(typ)
	v := value{ptr: true, cell: i}
	if i < 0 {
		v.goLit = "(*" + tn + ")(nil)"
		v.leanLit = "(none : Option (Ref " + tn + "))"
		v.show = "nil"
		return v
	}
	v.goLit = fmt.Sprintf("c%d", i)
	if s.lit {
		v.leanLit = fmt.Sprintf("(some (⟨%d⟩ : Ref %s))", s.addr(i), tn)
	} else {
		v.leanLit = fmt.Sprintf("hc%d", i)
	}
	return v
}

// ref gives the Lean term of a pointer field.
func (s *heapScenario) ref(typ *types.Named, i int) string {
	return s.ptr(typ, i).leanLit
}

// cellType gives the struct type of a node.
func cellStruct(n *types.Named) *types.Struct { return n.Underlying().(*types.Struct) }

// fieldPtrType gives the marked type that the field type points to, or nil.
func fieldPtrType(t types.Type) *types.Named { return translate.HeapPtrElem(t) }

// goSetup gives the statements of the Go side that make the nodes. A node
// that no argument names is used by another, or not used: `_ =` keeps Go
// from rejecting the variable.
func (s *heapScenario) goSetup() string {
	var b strings.Builder
	for i, c := range s.cells {
		st := cellStruct(c.typ)
		var fs []string
		for j, f := range c.fields {
			name := st.Field(j).Name()
			switch {
			case f.ptr && f.ref < 0:
				fs = append(fs, name+": nil")
			case f.ptr:
				fs = append(fs, fmt.Sprintf("%s: c%d", name, f.ref))
			case f.slice:
				fs = append(fs, name+": "+s.ptrSlice(st.Field(j).Type(), f.elems).goLit)
			default:
				fs = append(fs, name+": "+f.val.goLit)
			}
		}
		fmt.Fprintf(&b, "\t\tc%d := &%s{%s}\n\t\t_ = c%d\n", i, typeName(c.typ), strings.Join(fs, ", "), i)
	}
	return b.String()
}

// leanCell gives the Lean value of a node.
func (s *heapScenario) leanCell(c heapCell) string {
	st := cellStruct(c.typ)
	var fs []string
	for j, f := range c.fields {
		name := translate.LeanFieldName(st.Field(j).Name())
		if f.ptr {
			fs = append(fs, name+" := "+s.ref(fieldPtrType(st.Field(j).Type()), f.ref))
		} else if f.slice {
			fs = append(fs, name+" := "+s.ptrSlice(st.Field(j).Type(), f.elems).leanLit)
		} else {
			fs = append(fs, name+" := "+f.val.leanLit)
		}
	}
	return "({ " + strings.Join(fs, ", ") + " } : " + typeName(c.typ) + ")"
}

// leanSetup gives the lines of a do block in HeapM that make the nodes, in
// the order of their allocation: each node is a variable hc<i>.
func (s *heapScenario) leanSetup(indent string) string {
	var b strings.Builder
	for i, c := range s.cells {
		fmt.Fprintf(&b, "%slet hc%d ← Heap.new %s\n", indent, i, s.leanCell(c))
	}
	return b.String()
}

// leanMem gives the Lean definition of the state with the nodes in the
// stores: the same heap that leanSetup makes in the empty one. It is a
// closed term, so decide (and native_decide) can use it.
func (s *heapScenario) leanMem(name, mem string) string {
	if len(s.cells) == 0 {
		return fmt.Sprintf("def %s : %s := {}\n", name, mem)
	}
	var b strings.Builder
	fmt.Fprintf(&b, "def %s : %s :=\n", name, mem)
	var order []*types.TypeName
	seen := map[*types.TypeName]bool{}
	for _, c := range s.cells {
		tn := c.typ.Obj()
		if !seen[tn] {
			seen[tn] = true
			order = append(order, tn)
			fmt.Fprintf(&b, "  let s_%s : Store %s := default\n", tn.Name(), typeName(c.typ))
		}
	}
	for _, c := range s.cells {
		fmt.Fprintf(&b, "  let s_%s := (s_%s.alloc %s).2\n", c.typ.Obj().Name(), c.typ.Obj().Name(), s.leanCell(c))
	}
	var fs []string
	for _, tn := range order {
		fs = append(fs, fmt.Sprintf("%s := s_%s", translate.HeapStoreField(tn), tn.Name()))
	}
	fmt.Fprintf(&b, "  { %s }\n", strings.Join(fs, ", "))
	return b.String()
}

// show gives the text of the node i (-1 for nil) as the two sides print a
// node, but with the values as the inputs show them.
func (s *heapScenario) show(ids map[int]int, i int) string {
	if i < 0 {
		return "nil"
	}
	c := s.cells[i]
	name := c.typ.Obj().Name()
	if id, ok := ids[i]; ok {
		return fmt.Sprintf("%s#%d", name, id)
	}
	id := len(ids)
	ids[i] = id
	var fs []string
	for _, f := range c.fields {
		if f.ptr {
			fs = append(fs, s.show(ids, f.ref))
		} else if f.slice {
			var es []string
			for _, e := range f.elems {
				es = append(es, s.show(ids, e))
			}
			fs = append(fs, "["+strings.Join(es, " ")+"]")
		} else {
			fs = append(fs, f.val.show)
		}
	}
	return fmt.Sprintf("%s#%d{%s}", name, id, strings.Join(fs, " "))
}

// showArgs sets the text of the pointer arguments: one numbering for all of
// them, so an alias shows as T#0 twice.
func (s *heapScenario) showArgs(args []value) {
	ids := map[int]int{}
	for i := range args {
		if args[i].ptr {
			args[i].show = s.show(ids, args[i].cell)
		}
	}
}

// heapInputWhy says why the test cannot make a node of the marked type n, or
// gives "".
func heapInputWhy(n *types.Named) string {
	return heapInputWhy1(n, map[*types.TypeName]bool{})
}

func heapInputWhy1(n *types.Named, visiting map[*types.TypeName]bool) string {
	if visiting[n.Obj()] {
		return ""
	}
	visiting[n.Obj()] = true
	st := cellStruct(n)
	for i := 0; i < st.NumFields(); i++ {
		f := st.Field(i)
		if f.Embedded() {
			return fmt.Sprintf("the type %s has an embedded field", n.Obj().Name())
		}
		if u := translate.HeapPtrElem(f.Type()); u != nil {
			if why := heapInputWhy1(u, visiting); why != "" {
				return why
			}
			continue
		}
		if u := heapSliceElem(f.Type()); u != nil {
			if why := heapInputWhy1(u, visiting); why != "" {
				return why
			}
			continue
		}
		if !heapScalar(f.Type()) {
			return fmt.Sprintf("the field %s of %s is %s, which the test cannot make or print in a node (it makes integers, booleans, strings, and slices, arrays and maps of them, pointers to //lean:heap types, and slices of those pointers)", f.Name(), n.Obj().Name(), types.TypeString(f.Type(), messageQualifier))
		}
	}
	return ""
}

// heapScalar tells if the test makes and prints a field of type t in a node:
// a basic type (not a float, and not a named type, whose String method the
// model does not run), and a slice, an array or a map of these.
func heapScalar(t types.Type) bool {
	switch u := types.Unalias(t).(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
	case *types.Slice:
		return heapScalar(u.Elem())
	case *types.Array:
		return heapScalar(u.Elem())
	case *types.Map:
		k, ok := types.Unalias(u.Key()).(*types.Basic)
		return ok && k.Info()&(types.IsInteger|types.IsString) != 0 && heapScalar(u.Elem())
	}
	return false
}

// heapPtrOK tells if t is a pointer to a marked type that the test can make.
func heapPtrOK(t types.Type) bool {
	n := translate.HeapPtrElem(t)
	return n != nil && heapInputWhy(n) == ""
}

// heapTypes gives the marked types of the package that the test can make, in
// the order of the model.
func heapTypes(res *translate.Result) []*types.Named {
	var out []*types.Named
	for _, s := range res.Structs {
		if n := translate.HeapPtrElem(types.NewPointer(s.Type())); n != nil && heapInputWhy(n) == "" {
			out = append(out, n)
		}
	}
	return out
}

// heapPtrs tells which of the parameters, and which of the results of fn
// are pointers to marked types, and whether any is.
func heapPtrs(fn translate.Func) (params, results []bool, any bool) {
	sig := fn.Obj.Type().(*types.Signature)
	for _, p := range allParams(sig) {
		ok := translate.HeapPtrElem(p.Type()) != nil
		params = append(params, ok)
		any = any || ok
	}
	for i := 0; i < sig.Results().Len(); i++ {
		ok := translate.HeapPtrElem(sig.Results().At(i).Type()) != nil
		results = append(results, ok)
		any = any || ok
	}
	return params, results, any
}

// skipReason says why the test cannot call fn with pointers to marked types:
// a pointer type that it cannot make, or "".
func skipReason(fn translate.Func) string {
	sig := fn.Obj.Type().(*types.Signature)
	check := func(t types.Type) string {
		if n := translate.HeapPtrElem(t); n != nil {
			return heapInputWhy(n)
		}
		return ""
	}
	for _, p := range allParams(sig) {
		if why := check(p.Type()); why != "" {
			return why
		}
	}
	for i := 0; i < sig.Results().Len(); i++ {
		if why := check(sig.Results().At(i).Type()); why != "" {
			return why
		}
	}
	return ""
}

// goHeapHelpers gives the Go side of the print of nodes: a method of go2leanIDs
// for each type of the package that the test makes. The first visit of a
// node gives it the next number.
func goHeapHelpers(res *translate.Result) string {
	types_ := heapTypes(res)
	if len(types_) == 0 {
		return ""
	}
	var b strings.Builder
	b.WriteString(`// go2leanIDs numbers the nodes of a print in the order of their first visit.
type go2leanIDs struct{ seen []interface{} }

// at gives the number of p, and whether it was seen before.
func (ids *go2leanIDs) at(p interface{}) (int, bool) {
	for i, s := range ids.seen {
		if s == p {
			return i, true
		}
	}
	ids.seen = append(ids.seen, p)
	return len(ids.seen) - 1, false
}

`)
	for _, n := range types_ {
		name, tn := n.Obj().Name(), typeName(n)
		st := cellStruct(n)
		fmt.Fprintf(&b, "func (ids *go2leanIDs) show%s(p *%s) string {\n\tif p == nil {\n\t\treturn \"nil\"\n\t}\n\tid, again := ids.at(p)\n\tif again {\n\t\treturn fmt.Sprintf(\"%s#%%d\", id)\n\t}\n\tfs := []string{}\n", name, tn, name)
		for i := 0; i < st.NumFields(); i++ {
			f := st.Field(i)
			if u := translate.HeapPtrElem(f.Type()); u != nil {
				fmt.Fprintf(&b, "\tfs = append(fs, ids.show%s(p.%s))\n", u.Obj().Name(), f.Name())
			} else if u := heapSliceElem(f.Type()); u != nil {
				fmt.Fprintf(&b, "\t{\n\t\tes := []string{}\n\t\tfor _, e := range p.%s {\n\t\t\tes = append(es, ids.show%s(e))\n\t\t}\n\t\tfs = append(fs, \"[\"+strings.Join(es, \" \")+\"]\")\n\t}\n", f.Name(), u.Obj().Name())
			} else {
				fmt.Fprintf(&b, "\tfs = append(fs, fmt.Sprint(p.%s))\n", f.Name())
			}
		}
		fmt.Fprintf(&b, "\treturn fmt.Sprintf(\"%s#%%d{%%s}\", id, strings.Join(fs, \" \"))\n}\n\n", name)
	}
	return b.String()
}

// leanHeapHelpers gives the Lean side of the same print: for each type, a
// function of the state, the numbers so far and the pointer, that gives the
// text and the numbers after it.
func leanHeapHelpers(res *translate.Result) string {
	types_ := heapTypes(res)
	if len(types_) == 0 {
		return ""
	}
	var b strings.Builder
	seenT := "Array (String × Nat)"
	b.WriteString("\nmutual\n")
	for _, n := range types_ {
		name := n.Obj().Name()
		st := cellStruct(n)
		fmt.Fprintf(&b, "partial def diffShow_%s (m : %s) (seen : %s) (p : Option (Ref %s)) : String × %s :=\n", name, res.MemName, seenT, typeName(n), seenT)
		b.WriteString("  match p with\n  | none => (\"nil\", seen)\n  | some r =>\n")
		fmt.Fprintf(&b, "    match seen.findIdx? (fun e => e.1 == \"%s\" && e.2 == r.addr) with\n", name)
		fmt.Fprintf(&b, "    | some i => (\"%s#\" ++ toString i, seen)\n    | none =>\n", name)
		fmt.Fprintf(&b, "      let seen := seen.push (\"%s\", r.addr)\n      let id := seen.size - 1\n      let x := m.%s.read r\n", name, translate.HeapStoreField(n.Obj()))
		var parts []string
		for i := 0; i < st.NumFields(); i++ {
			f := st.Field(i)
			fl := translate.LeanFieldName(f.Name())
			if u := translate.HeapPtrElem(f.Type()); u != nil {
				fmt.Fprintf(&b, "      let (f%d, seen) := diffShow_%s m seen x.%s\n", i, u.Obj().Name(), fl)
			} else if u := heapSliceElem(f.Type()); u != nil {
				fmt.Fprintf(&b, "      let (f%dl, seen) := x.%s.data.toList.foldl (fun (acc : List String × %s) e => let r := diffShow_%s m acc.2 e; (acc.1 ++ [r.1], r.2)) ([], seen)\n", i, fl, seenT, u.Obj().Name())
				fmt.Fprintf(&b, "      let f%d := \"[\" ++ \" \".intercalate f%dl ++ \"]\"\n", i, i)
			} else {
				fmt.Fprintf(&b, "      let (f%d, seen) := (goShow x.%s, seen)\n", i, fl)
			}
			parts = append(parts, fmt.Sprintf("f%d", i))
		}
		fmt.Fprintf(&b, "      (\"%s#\" ++ toString id ++ \"{\" ++ \" \".intercalate [%s] ++ \"}\", seen)\n", name, strings.Join(parts, ", "))
	}
	b.WriteString("end\n")
	return b.String()
}

// leanHeapAct gives the definition of the call c as an action of HeapM that
// gives its text: it makes the nodes, calls the function, and gives the
// result and then the nodes that the pointer arguments and results reach,
// numbered in one walk (see the print of the Go side in goCall).
func leanHeapAct(res *translate.Result, name string, c call) string {
	var b strings.Builder
	fmt.Fprintf(&b, "\ndef %s : HeapM %s String := do\n", name, res.MemName)
	b.WriteString(c.scn.leanSetup("  "))
	fmt.Fprintf(&b, "  let go2leanR ← %s\n", leanFnCall(c.fn, c.args))
	b.WriteString(leanHeapText(c.fn, c.args, "go2leanR", "  ", ""))
	return b.String()
}

// leanFnCall gives the call of fn on the arguments.
func leanFnCall(fn translate.Func, args []value) string {
	call := fn.Name
	for _, a := range args {
		call += " " + a.leanLit
	}
	return call
}

// leanHeapText gives the lines that end the action: the state after the call
// is read, and the text is the result, " | " and the nodes of the pointer
// arguments. r is the Lean name of the result of the call (all the values
// that go2leanShow prints: the results, then the slices that are in-out).
// The numbering walks the pointer arguments first, in order, and then the
// pointer results.
//
// state is the Lean term of the state after the call, in a do block of IO
// (refute); in HeapM it is "" and the lines read it with get, and the block
// ends with the text; in IO it ends by printing the line RESULT.
func leanHeapText(fn translate.Func, args []value, r, indent, state string) string {
	sig := fn.Obj.Type().(*types.Signature)
	var b strings.Builder
	if state == "" {
		b.WriteString(indent + "let go2leanM ← get\n")
	} else {
		fmt.Fprintf(&b, "%slet go2leanM := %s\n", indent, state)
	}
	b.WriteString(indent + "let seen : Array (String × Nat) := #[]\n")
	var graph []string
	for i, a := range args {
		if !a.ptr {
			continue
		}
		n := translate.HeapPtrElem(allParams(sig)[i].Type())
		fmt.Fprintf(&b, "%slet (ga%d, seen) := diffShow_%s go2leanM seen %s\n", indent, i, n.Obj().Name(), a.leanLit)
		graph = append(graph, fmt.Sprintf("ga%d", i))
	}
	n := sig.Results().Len() + len(fn.InOut)
	var elems []string
	for i := 0; i < n; i++ {
		e := r
		if n > 1 {
			e = r + proj(i, n)
		}
		if i < sig.Results().Len() {
			if u := translate.HeapPtrElem(sig.Results().At(i).Type()); u != nil {
				fmt.Fprintf(&b, "%slet (gr%d, seen) := diffShow_%s go2leanM seen %s\n", indent, i, u.Obj().Name(), e)
				elems = append(elems, fmt.Sprintf("gr%d", i))
				continue
			}
		}
		elems = append(elems, "goShow "+e)
	}
	var text string
	switch n {
	case 0:
		text = `"()"`
	case 1:
		text = elems[0]
	default:
		text = `"(" ++ ` + strings.Join(elems, ` ++ ", " ++ `) + ` ++ ")"`
	}
	if len(graph) > 0 {
		text += ` ++ " | " ++ " ".intercalate [` + strings.Join(graph, ", ") + `]`
	}
	if state == "" {
		fmt.Fprintf(&b, "%slet _ := seen\n%spure (%s)\n", indent, indent, text)
	} else {
		fmt.Fprintf(&b, "%slet _ := seen\n%sIO.println (\"RESULT \" ++ (%s))\n", indent, indent, text)
	}
	return b.String()
}

// goHeapShown gives the lines of the Go side that print the nodes, and the
// expression of the text of the results with pointers in them: the pointer
// arguments are walked first, then the pointer results. It sets shown[i]
// for a result that is a pointer.
func goHeapShown(fn translate.Func, shown []string, results []string) (lines string, suffix string) {
	sig := fn.Obj.Type().(*types.Signature)
	var b strings.Builder
	b.WriteString("\t\tids := &go2leanIDs{}\n")
	var graph []string
	for i, p := range allParams(sig) {
		if n := translate.HeapPtrElem(p.Type()); n != nil {
			fmt.Fprintf(&b, "\t\tga%d := ids.show%s(a%d)\n", i, n.Obj().Name(), i)
			graph = append(graph, fmt.Sprintf("ga%d", i))
		}
	}
	for i := 0; i < sig.Results().Len(); i++ {
		if n := translate.HeapPtrElem(sig.Results().At(i).Type()); n != nil {
			fmt.Fprintf(&b, "\t\tgr%d := ids.show%s(%s)\n", i, n.Obj().Name(), results[i])
			shown[i] = fmt.Sprintf("gr%d", i)
		}
	}
	if len(graph) > 0 {
		suffix = ` + " | " + strings.Join([]string{` + strings.Join(graph, ", ") + `}, " ")`
	}
	return b.String(), suffix
}

// existing gives the cells of type n so far.
func (s *heapScenario) existing(n *types.Named) []int {
	var out []int
	for i, c := range s.cells {
		if c.typ.Obj() == n.Obj() {
			out = append(out, i)
		}
	}
	return out
}

// heapPtr makes an input of type t, a pointer to a marked type: nil, a node
// that an earlier argument already points to (an alias), or a new node. The
// first cases are fixed: case 0 is all nil, case 1 points every argument of
// a type to one node, case 2 gives each argument its own node.
func (g *gen) heapPtr(t types.Type) value {
	if g.scn == nil {
		g.scn = &heapScenario{}
	}
	n := translate.HeapPtrElem(t)
	return g.scn.ptr(n, g.pickCell(n, 0))
}

// pickCell chooses the node that a pointer of type *n points to: -1 for nil,
// the index of an earlier node, or a new node that it adds.
func (g *gen) pickCell(n *types.Named, depth int) int {
	s := g.scn
	ex := s.existing(n)
	switch {
	case g.edge == 0:
		return -1
	case g.edge == 1 && depth == 0:
		if len(ex) > 0 {
			return ex[0]
		}
		return g.newCell(n, depth)
	case g.edge == 2 && depth == 0:
		return g.newCell(n, depth)
	}
	r := g.rng.Intn(10)
	switch {
	case r < 2:
		return -1
	case r < 5 && len(ex) > 0:
		return ex[g.rng.Intn(len(ex))]
	case len(s.cells) < maxHeapCells && depth < 4:
		return g.newCell(n, depth)
	case len(ex) > 0:
		return ex[g.rng.Intn(len(ex))]
	}
	return -1
}

// newCell adds a node of type n: its fields first (the nodes that it points
// to), then the node, so a node points only to earlier ones.
func (g *gen) newCell(n *types.Named, depth int) int {
	s := g.scn
	st := cellStruct(n)
	fields := make([]heapField, st.NumFields())
	for i := range fields {
		ft := st.Field(i).Type()
		if u := translate.HeapPtrElem(ft); u != nil {
			ref := -1
			// A chain gets longer more often than a pointer is nil, and a
			// field often takes a node that exists (a shared tail).
			ex := s.existing(u)
			switch r := g.rng.Intn(10); {
			case r < 3:
			case r < 6 && len(ex) > 0:
				ref = ex[g.rng.Intn(len(ex))]
			case len(s.cells) < maxHeapCells-1 && depth < 3:
				ref = g.newCell(u, depth+1)
			}
			fields[i] = heapField{ptr: true, ref: ref}
			continue
		}
		if u := heapSliceElem(ft); u != nil {
			// An owned slice: each element is nil, a node that exists (shared),
			// or a new node, all made before this node.
			n := g.rng.Intn(4)
			if g.edge == 0 {
				n = 0
			}
			elems := []int{}
			for k := 0; k < n; k++ {
				ref := -1
				ex := s.existing(u)
				switch r := g.rng.Intn(10); {
				case r < 2:
				case r < 6 && len(ex) > 0:
					ref = ex[g.rng.Intn(len(ex))]
				case len(s.cells) < maxHeapCells-1 && depth < 3:
					ref = g.newCell(u, depth+1)
				}
				elems = append(elems, ref)
			}
			fields[i] = heapField{slice: true, elems: elems, val: s.ptrSlice(ft, elems)}
			continue
		}
		fields[i] = heapField{val: g.value(ft)}
	}
	s.cells = append(s.cells, heapCell{typ: n, fields: fields})
	return len(s.cells) - 1
}
