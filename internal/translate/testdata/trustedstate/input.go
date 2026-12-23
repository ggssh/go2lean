// Package trustedstate has //lean:trusted functions whose bodies run code that
// uses the state of the package, and that go2lean does not see as a call
// (issue #891): the model of the function has the state, and says nothing of
// what it does to it. The last functions do not use the state.
package trustedstate

import (
	"encoding/gob"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"reflect"
	"sort"
	"strings"
)

var N int

type I interface{ Foo() int }

type S struct{ X int }

func (S) Foo() int { return 1 }

// w is not in the model of I.
type w[T any] struct{ X T }

func (w[T]) Foo() int { N++; return 2 }

//lean:trusted
func Dynamic() { var x I = w[int]{}; x.Foo() }

type byN []int

func (b byN) Len() int           { return len(b) }
func (b byN) Less(i, j int) bool { N++; return b[i] < b[j] }
func (b byN) Swap(i, j int)      { b[i], b[j] = b[j], b[i] }

//lean:trusted
func Sort() { sort.Sort(byN{2, 1}) }

//lean:trusted
func Reflect() { reflect.ValueOf(w[int]{}).Method(0).Call(nil) }

//lean:trusted
func Hidden() { var x I = w[int]{}; reflect.ValueOf(x).Method(0).Call(nil) }

type text struct{ X int }

func (text) MarshalText() ([]byte, error) { N++; return nil, nil }

//lean:trusted
func New() { reflect.New(reflect.TypeOf(w[int]{})).MethodByName("Foo").Call(nil) }

//lean:trusted
func Gob() { gob.NewEncoder(io.Discard).Encode([]text{{1}}) }

//lean:trusted
func GobAny() { var x any = text{1}; gob.NewEncoder(io.Discard).Encode(x) }

//lean:trusted
func JSON() { json.Marshal([]text{{1}}) }

// Node is in the heap.
//
//lean:heap
type Node struct {
	V    int
	Next *Node
}

//lean:trusted
func Scan(n *Node) { fmt.Sscan("2", &n.V) }

//lean:trusted
func Decode(n *Node) { json.Unmarshal([]byte(`{"V": 2}`), n) }

//lean:ensures result == old(N)
func Run() int {
	Dynamic()
	return N
}

//lean:trusted
func Upper(s string) string { return strings.ToUpper(s) }

//lean:trusted
func Fail(s string) error { return errors.New(s) }

type pair struct{ a, b int }

//lean:trusted
func Pair() { fmt.Println(pair{1, 2}) }
