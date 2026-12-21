package translate

import (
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
