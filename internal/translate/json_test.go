package translate

import (
	"go/types"
	"strings"
	"testing"
)

func TestJSONCollectionGuards(t *testing.T) {
	for _, tc := range []struct {
		name string
		code string
		want string
	}{
		{"map callback", `type M map[string]string
func (M) MarshalJSON() ([]byte, error) { return nil, nil }
func f(m M) { json.Marshal(m) }`, "json.Marshal requires"},
		{"element callback", `type S string
func (*S) UnmarshalJSON([]byte) error { return nil }
func f(b []byte) { var x []S; json.Unmarshal(b, &x) }`, "json.Unmarshal requires &s"},
		{"map alias", `func f(b []byte, old map[string]string) { x := old; json.Unmarshal(b, &x) }`, "requires a fresh local collection"},
		{"map prior use", `func f(b []byte) int {
    x := map[string]string{}
    y := x
    json.Unmarshal(b, &x)
    return len(y)
}`, "requires a fresh local collection"},
		{"slice length", `func f(b []byte) {
    x := []string{"a"}
    json.Unmarshal(b, &x)
}`, "requires a fresh local collection"},
		{"slice capacity", `func f(b []byte) int {
    var x []string
    json.Unmarshal(b, &x)
    return cap(x)
}`, "can only be indexed"},
		{"slice nil", `func f(b []byte) bool {
    var x []string
    json.Unmarshal(b, &x)
    return x == nil
}`, "can only be indexed"},
		{"loop", `func f(b []byte) {
    var x []string
    for i := 0; i < 2; i++ { json.Unmarshal(b, &x) }
}`, "requires a fresh local collection"},
		{"opaque error", `func f(b []byte) string {
    var x []string
    if err := json.Unmarshal(b, &x); err != nil { return err.Error() }
    return ""
}`, "the error of json.Unmarshal used other than"},
		{"struct", `func f(b []byte) { var x struct{ S string }; json.Unmarshal(b, &x) }`, "json.Unmarshal requires &s"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := []byte("package p\nimport \"encoding/json\"\n" + tc.code)
			_, err := Sources(map[string][]byte{"input.go": src}, Options{})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("translation error = %v, want %q", err, tc.want)
			}
		})
	}
}

func TestJSONMarshalTextGuards(t *testing.T) {
	const text = `type Text string
func (v Text) MarshalText() ([]byte, error) { return []byte(v), nil }
`
	const entry = `
//lean:ensures true
func f(v Text) { json.Marshal(v) }`
	for _, tc := range []struct {
		name string
		code string
		want string
	}{
		{"value JSON precedence", text + `
func (Text) MarshalJSON() ([]byte, error) { return nil, nil }
` + entry, "MarshalJSON takes precedence"},
		{"promoted JSON precedence", `type JSON string
func (JSON) MarshalJSON() ([]byte, error) { return nil, nil }
type Text struct{ JSON }
func (Text) MarshalText() ([]byte, error) { return nil, nil }
` + entry, "MarshalJSON takes precedence"},
		{"promoted text", text + `type Outer struct{ Text }
func f(v Outer) { json.Marshal(v) }`, "directly declared value-receiver"},
		{"pointer argument", text + `func f(v *Text) { json.Marshal(v) }`, "concrete nongeneric value type"},
		{"pointer receiver", `type Text string
func (*Text) MarshalText() ([]byte, error) { return nil, nil }
` + entry, "json.Marshal requires a plain string"},
		{"interface", text + `func f(v interface{ MarshalText() ([]byte, error) }) { json.Marshal(v) }`, "concrete nongeneric value type"},
		{"any", text + `func f(v Text) { json.Marshal(any(v)) }`, "json.Marshal requires a plain string"},
		{"generic receiver", `type Text[T any] struct{}
func (Text[T]) MarshalText() ([]byte, error) { return nil, nil }
func f(v Text[int]) { json.Marshal(v) }`, "concrete nongeneric value type"},
		{"shared receiver", `type Text []byte
func (v Text) MarshalText() ([]byte, error) { v[0]++; return v, nil }
` + entry, "receiver made of scalar, array or struct values without shared storage"},
		{"input", `import "time"
type Text string
func (v Text) MarshalText() ([]byte, error) { time.Now(); return []byte(v), nil }
` + entry, "does not run in GoM"},
		{"shared state", `type Text string
var counter int
func (v Text) MarshalText() ([]byte, error) { counter++; return []byte(v), nil }
` + entry, "does not run in GoM"},
		{"global access in helper", `type Text string
var data = "global"
func helper() string { return data }
func (Text) MarshalText() ([]byte, error) { return []byte(helper()), nil }
` + entry, "callback uses the package variable data"},
		{"unchecked external effect", `import "os"
type Text string
func (Text) MarshalText() ([]byte, error) { return nil, os.Setenv("key", "value") }
` + entry, "callback calls os.Setenv (its effects are not checked)"},
		{"dynamic helper", `type Text string
func helper() []byte { return nil }
func (Text) MarshalText() ([]byte, error) { f := helper; return f(), nil }
` + entry, "callback calls a function value"},
		{"trusted method", `type Text string
//lean:trusted
func (Text) MarshalText() ([]byte, error) { return nil, nil }
` + entry, "MarshalText has no translated body"},
		{"trusted method with a reason", `type Text string
//lean:trusted reason
func (Text) MarshalText() ([]byte, error) { return nil, nil }
` + entry, "MarshalText has no translated body"},
		{"trusted helper", `type Text string
//lean:trusted
func helper() []byte { return nil }
func (Text) MarshalText() ([]byte, error) { return helper(), nil }
` + entry, "helper has no translated body"},
		{"absent body", `type Text string
func (Text) MarshalText() ([]byte, error)
` + entry, "selected MarshalText method has no translated body"},
		{"unsupported body", `type Text string
func (Text) MarshalText() ([]byte, error) { goto done; done: return nil, nil }
` + entry, "MarshalText did not translate"},
		{"reslice in helper", `type Text string
func helper() []byte { b := make([]byte, 1, 2); return b[:2] }
func (Text) MarshalText() ([]byte, error) { return helper(), nil }
//lean:may_panic
func f(v Text) { json.Marshal(v) }`, "reslices beyond a statically known length"},
		{"direct recursion", `type Text string
func (v Text) MarshalText() ([]byte, error) { json.Marshal(v); return nil, nil }
` + entry, "recursive functions"},
		{"recursion through caller", `type Text string
func (v Text) MarshalText() ([]byte, error) { f(v); return nil, nil }
` + entry, "recursive functions"},
		{"error text", text + `func f(v Text) string { _, err := json.Marshal(v); return err.Error() }`, "only be discarded or compared with nil"},
		{"error escape", text + `func f(v Text) ([]byte, error) { return json.Marshal(v) }`, "only be discarded or compared with nil"},
		{"error identity", text + `func f(v Text, old error) bool { _, err := json.Marshal(v); return err == old }`, "only be discarded or compared with nil"},
		{"error unwrap", `import "errors"
` + text + `func f(v Text) bool { _, err := json.Marshal(v); return errors.Unwrap(err) == nil }`, "only be discarded or compared with nil"},
		{"error to any", text + `func f(v Text) bool { var _, err any = json.Marshal(v); return err == nil }`, "only be discarded or compared with nil"},
		{"error in contract", `import "errors"
var sentinel = errors.New("sentinel")
` + text + `func f(v Text) bool {
    _, err := json.Marshal(v)
    //lean:invariant !errors.Is(err, sentinel)
    for i := 0; i < 1; i++ {}
    return err == nil
}`, "it cannot appear in a contract"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := []byte("package p\nimport \"encoding/json\"\n" + tc.code)
			_, err := Sources(map[string][]byte{"input.go": src}, Options{})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("translation error = %v, want %q", err, tc.want)
			}
		})
	}
}

func TestJSONMarshalTextDroppedCallback(t *testing.T) {
	const code = `package p
import "encoding/json"
type Text string
func (Text) MarshalText() ([]byte, error) { goto done; done: return nil, nil }
func Encode(v Text) { json.Marshal(v) }`
	res, err := Sources(map[string][]byte{"input.go": []byte(code)}, Options{Imported: true})
	if err != nil {
		t.Fatal(err)
	}
	encode := res.Package.Scope().Lookup("Encode").(*types.Func)
	if reason := res.why[funcKey(encode)]; !strings.Contains(reason, "MarshalText was left out") {
		t.Errorf("Encode omission reason = %q, want the unavailable MarshalText method", reason)
	}
	if strings.Contains(res.Gen, "def Encode") || strings.Contains(res.Gen, "Std.jsonMarshalText") {
		t.Fatal("generated a call to a dropped callback")
	}
}
