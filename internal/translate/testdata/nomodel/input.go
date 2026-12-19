package nomodel

import (
	"bytes"
	"slices"
	"strings"
	"unicode"
)

func SplitAfter(a, b []byte) int { return len(bytes.SplitAfter(a, b)) }

func Title(s string) string { return strings.Title(s) }

func Fold(r rune) rune { return unicode.SimpleFold(r) }

func Apply(f func(int) int, x int) int { return f(x) }

func Max(a []int) int { return slices.MaxFunc(a, func(x, y int) int { return x - y }) }

func Write(b *strings.Builder) int { return b.Cap() }
