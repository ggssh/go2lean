package testmain

import (
	"os"
	"testing"
)

func TestMain(m *testing.M) {
	if os.Getenv("GO2LEAN_TEST_INTEGRATION") == "" {
		os.Exit(0)
	}
	os.Exit(m.Run())
}
