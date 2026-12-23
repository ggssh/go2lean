package same

import "testing"

func kind() int { return 3 }

func TestKind(t *testing.T) {
	if kind() != 3 {
		t.Error("kind")
	}
}
