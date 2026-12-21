package seqranges

import (
	"maps"
	"slices"
	"strings"
)

func SumAll(a []int) int {
	s := 0
	for i, v := range slices.All(a) {
		s += i * v
	}
	return s
}

func SumValues(a []int) int {
	s := 0
	for v := range slices.Values(a) {
		s += v
	}
	return s
}

func FirstNeg(a []int) int {
	for v := range slices.Values(a) {
		if v < 0 {
			return v
		}
	}
	return 0
}

func KeySum(m map[string]int) int {
	s := 0
	for _, v := range maps.All(m) {
		s += v
	}
	for v := range maps.Values(m) {
		s += v
	}
	return s
}

func Count(m map[string]int) int {
	n := 0
	for range maps.Keys(m) {
		n++
	}
	return n
}

func Longest(m map[string]int) int {
	n := 0
	for k := range maps.Keys(m) {
		if len(k) > n {
			n = len(k)
		}
	}
	return n
}

func Pieces(s string) int {
	n := 0
	for p := range strings.SplitSeq(s, ",") {
		n += len(p)
		if len(p) == 0 {
			break
		}
	}
	return n
}

func Words(s string) int {
	n := 0
	for w := range strings.FieldsSeq(s) {
		n += len(w) * 10
	}
	for w := range strings.SplitAfterSeq(s, " ") {
		n += len(w)
	}
	for w := range strings.FieldsFuncSeq(s, func(r rune) bool { return r == 'a' }) {
		n += len(w) * 100
	}
	return n
}

func WriteBody(a []int) int {
	s := 0
	for i, v := range slices.All(a) {
		if i == 0 && len(a) > 1 {
			a[1] = 100
		}
		s += v
	}
	return s
}

func BackwardPath(parts []string) string {
	path := ""
	for _, part := range slices.Backward(parts) {
		if part == "" {
			continue
		}
		if part == "stop" {
			break
		}
		path += "." + part
	}
	return path
}

func BackwardLive(a []int) int {
	s := 0
	for i, v := range slices.Backward[[]int](a) {
		if i > 0 {
			a[i-1] = i
		}
		s += i + v
	}
	return s
}
