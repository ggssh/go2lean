package translate

import (
	"go/ast"
	"go/types"
)

// checkBufferCapacity rejects a program in which bytes.Buffer.Grow and
// UnreadByte or UnreadRune can both be called (issue #482).
//
// The model of bytes.Buffer has no capacity. Whether Grow moves the unread
// bytes to the front of the memory depends on the capacity, and then
// UnreadByte or UnreadRune just after it puts back no byte. Two buffers with
// the same bytes and different capacities (one of them made with Grow(1024))
// are the same value in the model, so the model gives them the same result
// where Go does not (the length of both after Grow and UnreadByte), and a
// proof of the model can be false of the program.
//
// The analysis is for the whole program, not for a function, so that no chain
// of calls (a buffer passed to a callee, kept in a field, or called through
// io.ByteScanner or a user interface) can hide it: the program is rejected
// if some function of the package, or of a package of the program that it
// uses, calls a method named Grow of a bytes.Buffer or of an interface, and
// some function calls a method named UnreadByte or UnreadRune of a
// bytes.Buffer or of an interface. A program that has only one of the two is
// accepted: the other Buffer methods do not depend on the capacity.
// strings.Builder has no Unread method, and strings.Reader and bytes.Reader
// have no capacity, so they are not affected. bufio has a model of the split
// functions only, not of Reader or Scanner.
func (t *translator) checkBufferCapacity() {
	var grow, unread []ast.Node
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		ast.Inspect(f, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			fn, ok := t.info.Uses[id].(*types.Func)
			if !ok {
				return true
			}
			fn = fn.Origin()
			if p := fn.Pkg(); p != nil && p != t.pkg && t.isDep(p) {
				m := t.depModelOf(fn)
				if m.bufGrow && grow == nil {
					grow = append(grow, n)
				}
				if m.bufUnread && unread == nil {
					unread = append(unread, n)
				}
			}
			sig, _ := fn.Type().(*types.Signature)
			if sig == nil || sig.Recv() == nil {
				return true
			}
			if !types.IsInterface(sig.Recv().Type()) {
				if path, name, _ := sysNamed(sig.Recv().Type()); path != "bytes" || name != "Buffer" {
					return true
				}
			}
			switch fn.Name() {
			case "Grow":
				if types.IsInterface(sig.Recv().Type()) && sig.Params().Len() != 1 {
					return true // not Grow(n int)
				}
				grow = append(grow, n)
			case "UnreadByte", "UnreadRune":
				unread = append(unread, n)
			}
			return true
		})
	}
	t.bufGrow, t.bufUnread = len(grow) > 0, len(unread) > 0
	if t.bufGrow && t.bufUnread {
		for _, n := range unread {
			t.unsupportedFix(n, "UnreadByte or UnreadRune in a program that can call bytes.Buffer.Grow",
				"the model of bytes.Buffer has no capacity: Grow moves the unread bytes in Go only if the capacity is small, so UnreadByte or UnreadRune after it can put back a byte or not, and two buffers with the same bytes and different capacities are the same value in the model, which proves a false result (issue #482). The program (this package, or a package of the program that it uses) calls Grow at "+t.fset.Position(grow[0].Pos()).String(),
				"Do not use Grow in the same program as UnreadByte and UnreadRune (remove the Grow, which only reserves room, or the Unread), or read with ReadByte and keep the byte")
		}
	}
}
