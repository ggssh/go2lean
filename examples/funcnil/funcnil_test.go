package funcnil

import "testing"

func TestFuncNil(t *testing.T) {
	for _, c := range []struct {
		pre, post bool
		want      int
	}{{true, true, 11}, {true, false, 10}, {false, true, 6}, {false, false, 5}} {
		if got := Pipeline(5, c.pre, c.post); got != c.want {
			t.Errorf("Pipeline(5, %v, %v) = %d, want %d", c.pre, c.post, got, c.want)
		}
	}
	if OrDefault(true, 4) != 5 || OrDefault(false, 4) != 8 {
		t.Errorf("OrDefault")
	}
	if Lookup(1, 4) != 8 || Lookup(2, 4) != 5 || Lookup(3, 4) != -1 || Lookup(9, 4) != -1 {
		t.Errorf("Lookup")
	}
	if Count() != 2 || Reset() != -1 || Method(3, 4) != 7 {
		t.Errorf("Count, Reset or Method")
	}
	defer func() {
		if recover() == nil {
			t.Errorf("CallNil did not panic")
		}
	}()
	CallNil(1)
}
