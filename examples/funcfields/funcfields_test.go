package funcfields

import "testing"

func TestFuncFields(t *testing.T) {
	inc := Op{Name: "inc", Apply: func(x int) int { return x + 1 }}
	if got := Twice(inc, 1); got != 3 {
		t.Errorf("Twice = %d", got)
	}
	if got := Then(inc, Adder(10), 1); got != 12 {
		t.Errorf("Then = %d", got)
	}
	if got := AddTwice(3, 4); got != 10 {
		t.Errorf("AddTwice = %d", got)
	}
	if got := ClampOp(Range{Lo: 0, Hi: 5}, 9); got != 5 {
		t.Errorf("ClampOp = %d", got)
	}
	if got := CountTo(2, 5); got != 10 {
		t.Errorf("CountTo = %d", got)
	}
	if got := Copied(1, 2); got != 6 {
		t.Errorf("Copied = %d", got)
	}
	defer func() {
		if recover() == nil {
			t.Errorf("a call of a nil field did not panic")
		}
	}()
	var o Op
	o.Apply(1)
}

func TestFuncContainers(t *testing.T) {
	if got := Pipeline(3); got != 8 {
		t.Errorf("Pipeline(3) = %d", got)
	}
	for name, want := range map[string]int{"double": 10, "inc": 6, "neg": 5} {
		if got := ApplyNamed(name, 5); got != want {
			t.Errorf("ApplyNamed(%q, 5) = %d, want %d", name, got, want)
		}
	}
	defer func() {
		if recover() == nil {
			t.Errorf("CallNil did not panic")
		}
	}()
	CallNil(1)
}
