package nomodel

import (
	"bytes"
	"maps"
	"strings"
	"unicode"
)

func ToTitle(a []byte) int { return len(bytes.ToTitle(a)) }

func Title(s string) string { return strings.Title(s) }

func Fold(r rune) rune { return unicode.SimpleFold(r) }

func Apply(f func(int) int, x int) int { return f(x) }

func Grow(m map[int]int) int {
	maps.Insert(m, maps.All(m))
	return len(m)
}

func Write(b *strings.Builder) int { return b.Cap() }
