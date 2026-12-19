package translate

import (
	"go/ast"
	"go/constant"
	"go/types"
	"strings"
	"unicode/utf8"
)

// The model does not know the text of fmt.Errorf, fmt.Sprintf and
// fmt.Sprint: it is an opaque function of the format and the arguments
// (lean/Go2Lean/Strings.lean). The proofs are sound if two calls with the
// same Lean arguments give the same text in Go. So each argument is its Go
// type and its value (fmtArg), and the translator rejects an argument whose
// text Go can make from more than its type and value: a named type (it can
// have a String method), and the dynamic type of an error (%T, %d, %#v,
// and an extra argument print it). A value of an error type of the package
// is an error argument: fmt prints the text of its Error method.
//
// The arguments of the %w verbs of fmt.Errorf are the errors that the error
// wraps (errorfW, errorfWs in lean/Go2Lean/Strings.lean).

// fmtCall translates fmt.Errorf, fmt.Sprintf or fmt.Sprint, or gives ok
// false if c is not a call of one of them.
func (f *funcCtx) fmtCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	for _, name := range []string{"Errorf", "Sprintf", "Sprint"} {
		if !isPkgFunc(t.info, c, "fmt", name) {
			continue
		}
		if c.Ellipsis.IsValid() {
			return t.unsupported(c, "fmt."+name+" with args..."), true
		}
		if name == "Sprint" {
			args, ok := f.fmtArgs(c, name, c.Args, nil)
			if !ok {
				return args, true
			}
			return "(← Std.fmtSprint " + args + ")", true
		}
		var verbs []fmtVerb
		verbsOK := false
		if v := t.info.Types[c.Args[0]].Value; v != nil && v.Kind() == constant.String {
			verbs, verbsOK = fmtVerbs(constant.StringVal(v))
		}
		if !verbsOK {
			verbs = nil
		}
		args, ok := f.fmtArgs(c, name, c.Args[1:], verbs)
		if !ok {
			return args, true
		}
		format := atom(f.value(c.Args[0]))
		if name == "Errorf" {
			// The arguments of the %w verbs are the errors that the error
			// wraps. fmt.Errorf with one %w has an Unwrap() error method,
			// and with more an Unwrap() []error method.
			var ws []string
			for i, v := range verbs {
				if v.verb == 'w' {
					ws = append(ws, f.valueAs(c.Args[1+i], types.Universe.Lookup("error").Type()))
				}
			}
			switch len(ws) {
			case 0:
				return "(errorf " + format + " " + args + ")", true
			case 1:
				return "(errorfW " + format + " " + args + " " + atom(ws[0]) + ")", true
			}
			return "(errorfWs " + format + " " + args + " [" + strings.Join(ws, ", ") + "])", true
		}
		return "(← Std.fmtSprintf " + format + " " + args + ")", true
	}
	return "", false
}

// fmtArgs translates the arguments of a fmt function to a Lean list of
// fmtArg values. verbs are the verbs of a constant format, or nil if the
// format is not a constant or has an argument index or a '*'.
func (f *funcCtx) fmtArgs(c *ast.CallExpr, name string, args []ast.Expr, verbs []fmtVerb) (string, bool) {
	t := f.t
	var out []string
	for i, a := range args {
		at := types.Default(t.info.Types[a].Type)
		if !isError(at) && t.errTypeOf(at) != nil {
			// A value of an error type of the package: fmt prints the text
			// of its Error method, as for an error.
			at = types.Universe.Lookup("error").Type()
		}
		if isError(at) {
			if name != "Sprint" {
				// An error argument needs a verb that prints its text.
				if verbs == nil || len(verbs) != len(args) || !verbs[i].printsText(name == "Errorf") {
					return t.unsupportedIn(a, "an error argument of fmt."+name+" with a format that is not a constant with one %v, %s or %q (or %w in fmt.Errorf) for each argument", issueErrors), false
				}
			}
			out = append(out, "fmtErrArg "+atom(f.valueAs(a, at)))
			continue
		}
		if verbs != nil && i < len(verbs) && verbs[i].verb == 'w' {
			return t.unsupported(a, "a %w verb with an argument that is not an error"), false
		}
		if sl, ok := types.Unalias(at).(*types.Slice); ok && name != "Sprint" && verbs != nil && len(verbs) == len(args) && verbs[i].verb == 'q' && verbs[i].flags == "" {
			// %q of an unnamed []byte prints the quoted text of the bytes,
			// as %q of the string of them. A named slice type can have a
			// String or Format method, so it is not accepted.
			if e, ok := types.Unalias(sl.Elem()).(*types.Basic); ok && e.Kind() == types.Byte {
				out = append(out, "fmtArg \"string\" (GoString.ofSlice "+atom(f.value(a))+")")
				continue
			}
		}
		b, ok := types.Unalias(at).(*types.Basic)
		if !ok || (!isInteger(b) && !isString(b) && !isBool(b) && !isFloat(b)) {
			return t.unsupported(a, "an argument of fmt."+name+" of type "+types.TypeString(at, t.qualifier)), false
		}
		ty := types.Typ[b.Kind()].Name()
		out = append(out, "fmtArg \""+ty+"\" "+f.fmtValue(a, at))
	}
	return "[" + strings.Join(out, ", ") + "]", true
}

// fmtValue gives the value of an argument of a fmt or log function, of the
// basic type at. fmtArg takes a value of any type with a FmtVal instance,
// so a constant has its type in the term: Lean reads a bare 1 as a Nat.
func (f *funcCtx) fmtValue(a ast.Expr, at types.Type) string {
	v := atom(f.valueAs(a, at))
	if b, ok := types.Unalias(at).(*types.Basic); ok && (isInteger(b) || isFloat(b)) && f.t.info.Types[a].Value != nil {
		return "(" + v + " : " + f.t.leanType(at, a) + ")"
	}
	return v
}

// fmtVerb is a verb of a format, such as %v, with its flags.
type fmtVerb struct {
	verb  rune
	flags string
}

// printsText tells if the verb prints only the text of an error, or
// "%!v(<nil>)" and the like for a nil error, and not its dynamic type.
func (v fmtVerb) printsText(errorf bool) bool {
	if strings.Contains(v.flags, "#") {
		return false
	}
	switch v.verb {
	case 'v', 's', 'q':
		return true
	case 'w':
		return errorf
	}
	return false
}

// fmtVerbs gives the verbs of a format, as fmt reads them. ok is false if
// the format has an argument index ("%[1]d") or a '*' width, or ends in the
// middle of a verb.
func fmtVerbs(format string) (verbs []fmtVerb, ok bool) {
	for i := 0; i < len(format); i++ {
		if format[i] != '%' {
			continue
		}
		i++
		start := i
		for i < len(format) && strings.IndexByte("+-# 0", format[i]) >= 0 {
			i++
		}
		flags := format[start:i]
		for i < len(format) && (format[i] >= '0' && format[i] <= '9' || format[i] == '.') {
			i++
		}
		if i >= len(format) || format[i] == '[' || format[i] == '*' {
			return nil, false
		}
		if format[i] == '%' {
			continue
		}
		r, size := utf8.DecodeRuneInString(format[i:])
		i += size - 1
		verbs = append(verbs, fmtVerb{verb: r, flags: flags})
	}
	return verbs, true
}
