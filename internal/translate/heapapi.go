package translate

import "go/types"

// The parts of the heap that the differential test and go2lean refute use to
// make an initial heap with pointer arguments (issue #327). They are the
// names that the model has, so that the inputs cannot name a type or a
// field differently from the model.

// HeapPtrElem gives T if ty is *T and T is a struct type marked //lean:heap
// (a pointer to it is an address in the heap, Option (Ref T) in Lean), and
// nil otherwise.
func HeapPtrElem(ty types.Type) *types.Named { return heapPtrElem(ty) }

// HeapStoreField gives the name of the field of the state Mem that holds the
// store of the marked type tn.
func HeapStoreField(tn *types.TypeName) string { return storeField(tn) }

// LeanFieldName gives the name that the model has for a field of a struct:
// the Go name, in guillemets if it is a Lean keyword.
func LeanFieldName(s string) string { return leanField(s) }
