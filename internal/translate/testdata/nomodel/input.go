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

func Prune(m map[int]int) int {
	maps.DeleteFunc(m, func(k, v int) bool { return v < 0 })
	return len(m)
}

func Write(b *strings.Builder) int { return b.Cap() }
