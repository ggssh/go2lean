package randreaderreject

import (
	"crypto/rand"
	"io"
)

// The model has one value for every reader, so an identity check would be true.
func Same(r io.Reader) bool {
	return r == rand.Reader
}

func Set(r io.Reader) {
	rand.Reader = r
}

func NotNil() bool {
	return rand.Reader != nil
}

func Get() io.Reader {
	return rand.Reader
}
