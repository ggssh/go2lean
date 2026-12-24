// Package textcap is of another module than its user.
package textcap

type M struct{ n int }

func (m M) Error() string {
	if cap([]byte("abc")) > 3 {
		return "a"
	}
	return "b"
}

func Get() error { return M{1} }

func Set() {}
