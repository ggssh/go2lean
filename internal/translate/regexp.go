package translate

import (
	"go/ast"
	"go/constant"
	"go/types"
	"regexp/syntax"
	"strings"
)

// The models of regexp (lean/Go2Lean/Regexp.lean) know a subset of the syntax
// of Go: literals, ., hex escapes, classes with ranges and \d \w \s, ^ $ \A \z \b \B,
// groups (also (?: ) and named), |, and the repetitions with their lazy forms.
// A pattern that is a constant is checked here: a pattern with another
// syntax gets a compile error in the model, but Go accepts it, so a proof
// about it would not be about Go.

// regexpMaxLen is the most bytes of a pattern that the model compiles
// (Re.maxLen): Go limits the height of the tree of a pattern to 1000, and the
// height is at most the length (TestRegexpHeight).
const regexpMaxLen = 1000

// regexpTooLong is the result of regexpSubsetError for a pattern that is too long.
const regexpTooLong = "too long"

// regexpSubsetError gives the part of a pattern that the model does not know,
// or "" if the model knows the pattern, or Go gives a syntax error for it
// (the model gives an error too).
func regexpSubsetError(p string) string {
	if _, err := syntax.Parse(p, syntax.Perl); err != nil {
		return ""
	}
	if len(p) > regexpMaxLen {
		return regexpTooLong
	}
	rs := []rune(p)
	for i := 0; i < len(rs); i++ {
		switch rs[i] {
		case '\\':
			if i+1 < len(rs) && strings.ContainsRune("pPQEC", rs[i+1]) {
				return `\` + string(rs[i+1])
			}
			i++
		case '(':
			if i+1 < len(rs) && rs[i+1] == '?' {
				rest := string(rs[i+2:])
				switch {
				case strings.HasPrefix(rest, ":"), strings.HasPrefix(rest, "P<"):
				case strings.HasPrefix(rest, "<") && !strings.HasPrefix(rest, "<=") && !strings.HasPrefix(rest, "<!"):
				default:
					return "(?" + string(rs[i+2:min(i+3, len(rs))])
				}
			}
		}
	}
	return ""
}

// checkRegexpPattern records an error for a constant pattern that the model
// does not know. A pattern that is not a constant is not checked: the model
// gives a compile error for it at run time (see docs/trust.md).
func (t *translator) checkRegexpPattern(e ast.Expr) {
	tv, ok := t.info.Types[e]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.String {
		return
	}
	bad := regexpSubsetError(constant.StringVal(tv.Value))
	if bad == regexpTooLong {
		t.unsupported(e, "a regexp pattern of more than 1000 bytes (the model compiles a pattern of at most 1000 bytes; see docs/trust.md)")
		return
	}
	if bad != "" {
		t.unsupported(e, "the regexp syntax "+bad+" (go2lean models literals, ., classes, ^ $ \\A \\z \\b \\B, groups, |, and the repetitions; see docs/trust.md)")
	}
}

// regexpByteViews are the methods of *regexp.Regexp whose results are views
// of the input slice b (regexp.go of Go: b[a[0]:a[1]:a[1]]).
var regexpByteViews = map[string]bool{"Find": true, "FindAll": true, "FindSubmatch": true, "FindAllSubmatch": true}

// regexpType tells if a type is regexp.Regexp.
func isRegexpType(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "regexp" && name == "Regexp"
}

// isRegexpLongest tells if c is a call of (*regexp.Regexp).Longest.
func (t *translator) isRegexpLongest(c *ast.CallExpr) bool {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Longest" {
		return false
	}
	fn := t.callee(c)
	if fn == nil {
		return false
	}
	recv := fn.Type().(*types.Signature).Recv()
	return recv != nil && isRegexpType(recv.Type())
}

// isCompileCall tells if e is regexp.Compile(p) or regexp.MustCompile(p): a
// new *Regexp that nothing else has.
func (t *translator) isCompileCall(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	return ok && (isPkgFunc(t.info, c, "regexp", "Compile") || isPkgFunc(t.info, c, "regexp", "MustCompile"))
}

// longestReceiverError gives why the receiver e of Longest cannot be taken as
// a value, or "" if it can (issue #545). Go's Longest sets a flag on the
// *Regexp that the pointer points to, so each other name of that pointer sees
// it. The model has a regexp as a value that Longest returns changed, which
// is the same only if the variable is the one name of its regexp.
func (t *translator) longestReceiverError(body *ast.BlockStmt, e ast.Expr) string {
	return t.soleNameError(body, e, soleName{
		what:   "Longest on a regexp",
		method: func(string) bool { return true },
		init:   t.isCompileCall,
	})
}

// longestStmt translates the statement re.Longest(): the model returns the
// regexp with the flag set, and the variable takes it. It reports whether c
// is such a call.
func (f *funcCtx) longestStmt(c *ast.CallExpr, ind int) bool {
	t := f.t
	if !t.isRegexpLongest(c) {
		return false
	}
	sel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
		t.unsupported(c, "a promoted Longest method")
		return true
	}
	if f.lit != nil {
		t.unsupported(c, "Longest in a function literal (the literal has the same pointer as the function around it)")
		return true
	}
	if why := t.longestReceiverError(f.fd.Body, sel.X); why != "" {
		t.unsupported(c, why)
		return true
	}
	f.assign(sel.X, "(← Std.regexpLongest "+atom(f.value(sel.X))+")", ind)
	return true
}
