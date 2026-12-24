// Package textcmp is of another module than its user.
package textcmp

type M struct{ n int }

func (m M) Error() string {
	if new(struct{}) == new(struct{}) {
		return "a"
	}
	return "b"
}

func Get() error { return M{1} }

func Set() {}
