package translate

import (
	"go/ast"
	"go/constant"
	"go/types"
	"strconv"
	"strings"
	"unicode/utf8"
)

// The model does not know the text of fmt.Errorf, fmt.Sprintf and
// fmt.Sprint, and of fmt.Fprint, Fprintln and Fprintf to a strings.Builder
// or a bytes.Buffer (stateCall): it is an opaque function of the format and the arguments
// (lean/Go2Lean/Strings.lean). The proofs are sound if two calls with the
// same Lean arguments give the same text in Go. So each argument is its Go
// type and its value (fmtArg), and the translator rejects an argument whose
// text Go can make from more than its type and value: a named type (it can
// have a String method), except the integer case in namedDecimalArg, and
// the dynamic type of an error (%T, %d, %#v,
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
			args, ok := f.fmtArgs(c, name, c.Args, nil, nil)
			if !ok {
				return args, true
			}
			return "(← Std.fmtSprint " + args + ")", true
		}
		if name == "Sprintf" {
			if term, ok := f.fmtExactCall(c); ok {
				return term, true
			}
		}
		verbs := t.constFmtVerbs(c.Args[0])
		errT := types.Universe.Lookup("error").Type()
		// A %w verb needs its operand: with none Go prints "%!w(MISSING)"
		// and wraps nothing.
		wraps := false
		if name == "Errorf" {
			for i, v := range verbs {
				if v.verb != 'w' {
					continue
				}
				if i >= len(c.Args)-1 {
					return t.unsupported(c, "a %w verb of fmt.Errorf with no operand"), true
				}
				wraps = true
			}
		}
		// The operand of a %w verb is the error that Errorf wraps, and it
		// is also an argument of the text. Go evaluates it once, so if its
		// term has an effect (a call), every operand is bound to a name, in
		// order, and the argument and the wrapped error use the name.
		var bind *fmtBind
		if wraps {
			for i, v := range verbs {
				at := types.Default(t.info.Types[c.Args[1+i]].Type)
				if v.verb == 'w' && (isError(at) || t.errTypeOf(at) != nil) && strings.Contains(f.valueAs(c.Args[1+i], errT), "←") {
					bind = &fmtBind{names: make([]string, len(c.Args)-1)}
				}
			}
		}
		args, ok := f.fmtArgs(c, name, c.Args[1:], verbs, bind)
		if !ok {
			return args, true
		}
		format := atom(f.value(c.Args[0]))
		var term string
		if name == "Errorf" {
			// fmt.Errorf with one %w has an Unwrap() error method, and
			// with more an Unwrap() []error method.
			var ws []string
			for i, v := range verbs {
				if v.verb != 'w' {
					continue
				}
				if bind != nil && bind.names[i] != "" {
					ws = append(ws, bind.names[i])
				} else {
					ws = append(ws, f.valueAs(c.Args[1+i], errT))
				}
			}
			switch len(ws) {
			case 0:
				term = "(errorf " + format + " " + args + ")"
			case 1:
				term = "(errorfW " + format + " " + args + " " + atom(ws[0]) + ")"
			default:
				term = "(errorfWs " + format + " " + args + " [" + strings.Join(ws, ", ") + "])"
			}
		} else {
			return "(← Std.fmtSprintf " + format + " " + args + ")", true
		}
		if bind != nil {
			return "(← do " + strings.Join(bind.lets, "; ") + "; pure " + term + ")", true
		}
		return term, true
	}
	return "", false
}

// constFmtVerbs gives the verbs of a format that is a constant, or nil if it
// is not one, or has an argument index or a '*'.
func (t *translator) constFmtVerbs(format ast.Expr) []fmtVerb {
	if v := t.info.Types[format].Value; v != nil && v.Kind() == constant.String {
		if verbs, ok := fmtVerbs(constant.StringVal(v)); ok {
			return verbs
		}
	}
	return nil
}

// fmtArgs translates the arguments of a fmt function to a Lean list of
// fmtArg values, or gives ok false if the model cannot tell the text of an
// argument from the text of another value. name is Errorf, Sprintf or Sprint,
// or Fprintf, Fprint or Fprintln to a buffer. verbs are the verbs of a constant format, or nil if the
// format is not a constant or has an argument index or a '*'.
// If bind is not nil, each argument that is not a constant is bound to a
// name by a let of bind, and the list has the name.
func (f *funcCtx) fmtArgs(c *ast.CallExpr, name string, args []ast.Expr, verbs []fmtVerb, bind *fmtBind) (string, bool) {
	t := f.t
	decimal := t.namedDecimalArg(c)
	hasFormat := strings.HasSuffix(name, "f")
	var out []string
	for i, a := range args {
		if strings.HasPrefix(name, "F") && isNil(t.info, a) {
			// The one opaque argument with one text for each verb: nil.
			out = append(out, "fmtOpaque ()")
			continue
		}
		at := types.Default(t.info.Types[a].Type)
		if decimal != nil {
			at = decimal
		} else if !isError(at) && t.errTypeOf(at) != nil {
			// A value of an error type of the package: fmt prints the text
			// of its Error method, as for an error.
			at = types.Universe.Lookup("error").Type()
		}
		if isError(at) {
			if hasFormat {
				// An error argument needs a verb that prints its text.
				if verbs == nil || len(verbs) != len(args) || !verbs[i].printsText(name == "Errorf") {
					why := "a format that is not a constant with one %v, %s or %q (or %w in fmt.Errorf) for each argument"
					switch {
					case verbs == nil:
						why = "a format that is not a constant, or has an argument index or a '*'"
					case len(verbs) != len(args):
						why = "a format with " + strconv.Itoa(len(verbs)) + " verbs for " + strconv.Itoa(len(args)) + " arguments"
					default:
						why = "the verb %" + verbs[i].flags + string(verbs[i].verb) + ", which does not print the text of the error (or wrap it, for %w)"
					}
					return t.unsupportedIn(a, "an error argument of fmt."+name+" with "+why, issueErrors), false
				}
			}
			out = append(out, "fmtErrArg "+atom(bind.name(i, a, f.valueAs(a, at), f)))
			continue
		}
		if verbs != nil && i < len(verbs) && verbs[i].verb == 'w' {
			return t.unsupported(a, "a %w verb with an argument that is not an error"), false
		}
		if sl, ok := types.Unalias(at).(*types.Slice); ok && hasFormat && verbs != nil && len(verbs) == len(args) && verbs[i].verb == 'q' && verbs[i].flags == "" {
			// %q of an unnamed []byte prints the quoted text of the bytes,
			// as %q of the string of them. A named slice type can have a
			// String or Format method, so it is not accepted.
			if e, ok := types.Unalias(sl.Elem()).(*types.Basic); ok && e.Kind() == types.Byte {
				out = append(out, "fmtArg \"string\" (GoString.ofSlice "+atom(bind.name(i, a, f.value(a), f))+")")
				continue
			}
		}
		if p, ok := types.Unalias(at).(*types.Pointer); ok && isBigInt(p.Elem()) {
			return t.unsupported(a, "a *big.Int argument of fmt."+name+" other than the only argument of fmt.Sprintf with a constant format of literal text (without %) around one plain %d (no flag, width or precision)"), false
		}
		b, ok := types.Unalias(at).(*types.Basic)
		if !ok || (!isInteger(b) && !isString(b) && !isBool(b) && !isFloat(b)) {
			return t.unsupported(a, "an argument of fmt."+name+" of type "+types.TypeString(at, t.qualifier)), false
		}
		ty := types.Typ[b.Kind()].Name()
		out = append(out, "fmtArg \""+ty+"\" "+bind.name(i, a, f.fmtValue(a, at), f))
	}
	return "[" + strings.Join(out, ", ") + "]", true
}

// namedDecimalArg recognizes Sprintf with one named integer, one plain %d,
// and literal text (including %%). Go prints the underlying integer in
// this form. checkFmtHooks still checks for a Format method.
func (t *translator) namedDecimalArg(c *ast.CallExpr) *types.Basic {
	if c.Ellipsis.IsValid() || len(c.Args) != 2 || !isPkgFunc(t.info, c, "fmt", "Sprintf") {
		return nil
	}
	// Match the static operand type, also during monomorphization. The
	// format hook checks must see the same method set as this path.
	named, ok := types.Unalias(t.info.Types[c.Args[1]].Type).(*types.Named)
	if !ok || !plainNamed(named) || !isInteger(named) {
		return nil
	}
	v := t.info.Types[c.Args[0]].Value
	if v == nil || v.Kind() != constant.String {
		return nil
	}
	format := strings.ReplaceAll(constant.StringVal(v), "%%", "")
	if strings.Count(format, "%") != 1 || !strings.Contains(format, "%d") {
		return nil
	}
	return named.Underlying().(*types.Basic)
}

// fmtBind binds the arguments of a fmt call to names, to evaluate each once.
type fmtBind struct {
	lets  []string // the `let` of each bound argument, in order
	names []string // the name of argument i, or "" if it is not bound
}

// name gives the term for argument i with the value term v: a name that is
// bound to v, or v if b is nil or the argument is a constant.
func (b *fmtBind) name(i int, a ast.Expr, v string, f *funcCtx) string {
	if b == nil || f.t.info.Types[a].Value != nil {
		return v
	}
	n := f.tmp("a")
	b.lets = append(b.lets, "let "+n+" := "+atom(v))
	b.names[i] = n
	return n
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
	verbs = []fmtVerb{} // not nil: nil is for a format that is not understood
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
		// The width, and then the precision: one '.' with its digits. A
		// second '.' is the verb ("%..w" is the verb '.', and then "w": it
		// does not wrap the operand).
		for i < len(format) && format[i] >= '0' && format[i] <= '9' {
			i++
		}
		if i < len(format) && format[i] == '.' {
			i++
			for i < len(format) && format[i] >= '0' && format[i] <= '9' {
				i++
			}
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

// fmtExactCall translates the calls of fmt.Sprintf whose text the library
// has exactly (issues #640, #449), or gives ok false for any other call,
// which goes on the opaque path of fmtCall. They are
//
//	fmt.Sprintf("%v", err)                  Std.fmtSprintfError
//	fmt.Sprintf(pre+"%q"+sep+"%v"+post, key, err)
//	                                        Std.fmtSprintfQuotedError
//	fmt.Sprintf(pre+"%d"+post, x)           Std.bigIntFormatD, x a *big.Int
//
// with a constant format, literals pre, sep and post that have no other %, no
// flag, width or precision, a key of the type string, and err an error (an
// error value, or a value of an error type of the package, which toError
// accepts only as &T{...}: a nil *T in an error is not a nil error). The
// arguments that fmt prints with a user-defined Format, GoString, String or
// Error that has an effect are rejected by checkFmtHooks before this: this
// does not weaken it. A nil error prints <nil> with %v, and a nil *big.Int
// prints <nil> with %d.
func (f *funcCtx) fmtExactCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	v := t.info.Types[c.Args[0]].Value
	if v == nil || v.Kind() != constant.String || c.Ellipsis.IsValid() {
		return "", false
	}
	format := constant.StringVal(v)
	args := c.Args[1:]

	errT := types.Universe.Lookup("error").Type()
	isErrArg := func(a ast.Expr) bool {
		at := types.Default(t.info.Types[a].Type)
		return at != nil && (isError(at) || t.errTypeOf(at) != nil) && !t.hasUnsupportedErrorRequires()
	}
	// cut splits s at its first %, which must start verb, and gives the text
	// before and after it.
	cut := func(s, verb string) (before, after string, ok bool) {
		i := strings.IndexByte(s, '%')
		if i < 0 || !strings.HasPrefix(s[i:], verb) {
			return "", "", false
		}
		return s[:i], s[i+len(verb):], true
	}
	switch len(args) {
	case 1:
		if pre, post, ok := cut(format, "%v"); ok && pre == "" && post == "" && isErrArg(args[0]) {
			return "(← Std.fmtSprintfError " + atom(f.valueAs(args[0], errT)) + ")", true
		}
		pre, post, ok := cut(format, "%d")
		if !ok || strings.Contains(post, "%") {
			return "", false
		}
		at := types.Unalias(t.info.Types[args[0]].Type)
		p, isPtr := at.(*types.Pointer)
		if !isPtr || !isBigInt(p.Elem()) {
			return "", false
		}
		// The pointer itself, not what it points to: a nil one is <nil>.
		term := "(← Std.bigIntFormatD " + atom(f.value(args[0])) + ")"
		if pre != "" {
			term = "(← GoString.concat " + stringLit(pre) + " " + term + ")"
		}
		if post != "" {
			term = "(← GoString.concat " + term + " " + stringLit(post) + ")"
		}
		return term, true
	case 2:
		// ErrType reads Error with valueD. Its proof must cover every
		// receiver, but the quoted model can panic if its result is too
		// long. Keep the opaque formatting model in these methods.
		if f.fd != nil && f.fd.Name.Name == "Error" {
			if recv := f.sig.Recv(); recv != nil && t.errTypeOf(recv.Type()) != nil {
				return "", false
			}
		}
		pre, rest, ok := cut(format, "%q")
		if !ok {
			return "", false
		}
		sep, post, ok := cut(rest, "%v")
		if !ok || strings.Contains(post, "%") {
			return "", false
		}
		kt, isBasic := types.Unalias(types.Default(t.info.Types[args[0]].Type)).(*types.Basic)
		if !isBasic || kt.Kind() != types.String || !isErrArg(args[1]) {
			return "", false
		}
		return "(← Std.fmtSprintfQuotedError " + stringLit(pre) + " " + atom(f.valueAs(args[0], types.Typ[types.String])) +
			" " + stringLit(sep) + " " + atom(f.valueAs(args[1], errT)) + " " + stringLit(post) + ")", true
	}
	return "", false
}

// hasUnsupportedErrorRequires reports whether an Error method has a
// precondition the ErrType instance cannot satisfy for all represented
// receivers. It uses the same precondition check as the instance (#657).
func (t *translator) hasUnsupportedErrorRequires() bool {
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if ok && fd.Recv != nil && fd.Name.Name == "Error" && errMethodRequires(t, fd) != "" {
				return true
			}
		}
	}
	return false
}
