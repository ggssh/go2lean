package diff

import (
	"fmt"
	"go/types"
	"strconv"
	"strings"
)

// The inputs and the results of the types with state: *strings.Builder,
// *bytes.Buffer, *strings.Reader, *bytes.Reader and time.Time (issue #60).
//
// A buffer or a builder is made from a string input, and a reader too. All of
// them print as their text (a buffer, a builder), the number of unread bytes (a
// reader), or the seconds and nanoseconds since the Unix epoch (a time), on
// both sides.

// stateKind tells which of those types t is: "buffer", "builder", "strreader",
// "bytesreader" or "time", or "".
func stateKind(t types.Type) string {
	t = types.Unalias(t)
	ptr := false
	if p, ok := t.(*types.Pointer); ok {
		t = types.Unalias(p.Elem())
		ptr = true
	}
	n, ok := t.(*types.Named)
	if !ok || n.Obj().Pkg() == nil {
		return ""
	}
	switch n.Obj().Pkg().Path() + "." + n.Obj().Name() {
	case "bytes.Buffer":
		if ptr {
			return "buffer"
		}
	case "strings.Builder":
		if ptr {
			return "builder"
		}
	case "strings.Reader":
		if ptr {
			return "strreader"
		}
	case "bytes.Reader":
		if ptr {
			return "bytesreader"
		}
	case "time.Time":
		if !ptr {
			return "time"
		}
	}
	return ""
}

// leanStateType gives the Lean type of those types.
func leanStateType(kind string) string {
	switch kind {
	case "buffer":
		return "(Option Go2Lean.Buffer)"
	case "builder":
		return "(Option Go2Lean.Builder)"
	case "strreader", "bytesreader":
		return "(Option Go2Lean.StrReader)"
	case "time":
		return "Go2Lean.Time"
	}
	return ""
}

// timeSeconds are the seconds that a Time input uses first: the epoch, the zero
// Time, the end of the year 9999, a leap day, a day at the end of a month, and
// a time of the year 1.
var timeSeconds = []int64{0, 1, -1, 86399, 86400, 1700000000, -62135596800, 253402300799, 951782400, 1709164800,
	1456704000, -62135596801, -2208988800, 4102444800, 31536000, 1230768000, 1233446400, -1}

// stateValue makes an input of one of those types.
func (g *gen) stateValue(kind string) value {
	if kind == "time" {
		var sec int64
		switch {
		case g.edge < len(timeSeconds) && g.rng.Intn(2) == 0:
			sec = timeSeconds[g.edge]
		case g.rng.Intn(2) == 0:
			sec = timeSeconds[g.rng.Intn(len(timeSeconds))]
		default:
			sec = int64(g.rng.Intn(4000000000)) - 1000000000
			if g.rng.Intn(4) == 0 {
				sec = int64(g.rng.Intn(1<<40)) - 1<<39
			}
		}
		nsec := []int64{0, 1, 500000000, 999999999}[g.rng.Intn(4)]
		if g.rng.Intn(2) == 0 {
			nsec = int64(g.rng.Intn(1000000000))
		}
		return value{
			goLit:   fmt.Sprintf("time.Unix(%d, %d).UTC()", sec, nsec),
			leanLit: fmt.Sprintf("(Go2Lean.Time.mk ((%d : Int) * 1000000000 + %d))", sec, nsec),
			show:    fmt.Sprintf("%d.%09d", sec, nsec),
		}
	}
	s := g.str()
	text, _ := strconv.Unquote(s.goLit)
	data := "GoString.toSlice " + s.leanLit
	switch kind {
	case "buffer":
		return value{goLit: "bytes.NewBufferString(" + s.goLit + ")",
			leanLit: "(some ({ data := " + data + " } : Go2Lean.Buffer))", show: strconv.Quote(text)}
	case "builder":
		return value{goLit: "func() *strings.Builder { b := new(strings.Builder); b.WriteString(" + s.goLit + "); return b }()",
			leanLit: "(some ({ data := " + data + " } : Go2Lean.Builder))", show: strconv.Quote(text)}
	}
	goLit, tag := "strings.NewReader("+s.goLit+")", ""
	if kind == "bytesreader" {
		goLit, tag = "bytes.NewReader([]byte("+s.goLit+"))", ", isBytes := true"
	}
	return value{goLit: goLit,
		leanLit: "(some ({ data := " + data + ", size := (" + data + ").len" + tag + " } : Go2Lean.StrReader))", show: strconv.Quote(text)}
}

// goShowHelper prints the values of those types, as the Lean side does.
const goShowHelper = `func go2leanShow(x interface{}) string {
	switch v := x.(type) {
	case *bytes.Buffer:
		if v == nil {
			return "<nil>"
		}
		return v.String()
	case *strings.Builder:
		if v == nil {
			return "<nil>"
		}
		return v.String()
	case *strings.Reader:
		return fmt.Sprint(v.Len())
	case *bytes.Reader:
		return fmt.Sprint(v.Len())
	case time.Time:
		return fmt.Sprintf("%d.%09d", v.Unix(), v.Nanosecond())
	}
	return fmt.Sprint(x)
}

`

// leanStateShow gives the Lean instances that print those types, and struct{}.
const leanStateShow = `
instance : GoShow Unit := ⟨fun _ => "{}"⟩
instance : GoShow (Option Go2Lean.Buffer) := ⟨fun p => match p with | some b => goShow (Std.bufferString b) | none => "<nil>"⟩
instance : GoShow (Option Go2Lean.Builder) := ⟨fun p => match p with | some b => goShow (Std.builderString b) | none => "<nil>"⟩
instance : GoShow (Option Go2Lean.StrReader) := ⟨fun p => match p with | some r => toString (Std.strReaderLen r).toInt | none => "<nil>"⟩
instance : GoShow Go2Lean.Time := ⟨fun t =>
  let pad := toString (t.ns % 1000000000)
  toString (t.ns / 1000000000) ++ "." ++ String.mk (List.replicate (9 - pad.length) '0') ++ pad⟩
`

// showsState tells if the value of type t is printed by go2leanShow.
func showsState(t types.Type) bool { return stateKind(t) != "" }

// strings.Join is used by the callers.
var _ = strings.Join
