package translate

import (
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestTrustedPrograms translates small programs in which a proof of the
// contract of Run or Go would be false if go2lean did not see what the body of
// the trusted function does (issues #911, #905, #906, #897), and programs near
// to them that it must accept.
func TestTrustedPrograms(t *testing.T) {
	golden.Run(t, "testdata/trustedprograms", func(src []byte) (string, error) {
		res, err := Sources(map[string][]byte{"input.go": src}, Options{})
		if err != nil {
			return "", err
		}
		return res.Gen, nil
	})
}
