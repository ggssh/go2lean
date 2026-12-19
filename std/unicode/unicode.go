// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// This is a copy of some functions of the package unicode from Go 1.27.4
// (letter.go, graphic.go and digit.go), with //lean: contracts added for
// go2lean, and the tables that they use (tables.go). The changes, so that
// go2lean can translate it:
//
//   - A table is a RangeTable value, not a *RangeTable, and is16 reads an
//     entry as a value, not as &ranges[i].
//   - The type of CaseRange.Delta is [MaxCase]rune, not d.
//   - lookupCaseRange gives the index of the entry, or -1, not a pointer.
//   - IsPrint calls is for each table of PrintRanges, and IsGraphic for each
//     table of GraphicRanges, not In.
//   - Is is is, because its parameter is not a *RangeTable.
//
// TestSameAsStd checks that each function gives the same result as the
// standard library for each rune from -1 to MaxRune + 1, and some more.
package unicode

const (
	MaxRune         = '\U0010FFFF' // Maximum valid Unicode code point.
	ReplacementChar = '�'          // Represents invalid code points.
	MaxASCII        = '\u007F'     // maximum ASCII value.
	MaxLatin1       = 'ÿ'          // maximum Latin-1 value.
)

const (
	pC     = 1 << iota // a control character.
	pP                 // a punctuation character.
	pN                 // a numeral.
	pS                 // a symbolic character.
	pZ                 // a spacing character.
	pLu                // an upper-case letter.
	pLl                // a lower-case letter.
	pp                 // a printable character according to Go's definition.
	pg     = pp | pZ   // a graphical character according to the Unicode definition.
	pLo    = pLl | pLu // a letter that is neither upper nor lower case.
	pLmask = pLo
)

// RangeTable defines a set of Unicode code points by listing the ranges of
// code points within the set. The ranges are listed in two slices
// to save space: a slice of 16-bit ranges and a slice of 32-bit ranges.
// The two slices must be in sorted order and non-overlapping.
// Also, R32 should contain only values >= 0x10000 (1<<16).
type RangeTable struct {
	R16         []Range16
	R32         []Range32
	LatinOffset int // number of entries in R16 with Hi <= MaxLatin1
}

// Range16 represents of a range of 16-bit Unicode code points. The range runs from Lo to Hi
// inclusive and has the specified stride.
type Range16 struct {
	Lo     uint16
	Hi     uint16
	Stride uint16
}

// Range32 represents of a range of Unicode code points and is used when one or
// more of the values will not fit in 16 bits. The range runs from Lo to Hi
// inclusive and has the specified stride. Lo and Hi must always be >= 1<<16.
type Range32 struct {
	Lo     uint32
	Hi     uint32
	Stride uint32
}

// CaseRange represents a range of Unicode code points for simple (one
// code point to one code point) case conversion.
// The range runs from Lo to Hi inclusive, with a fixed stride of 1. Deltas
// are the number to add to the code point to reach the code point for a
// different case for that character. They may be negative. If zero, it
// means the character is in the corresponding case. There is a special
// case representing sequences of alternating corresponding Upper and Lower
// pairs. It appears with a fixed Delta of
//
//	{UpperLower, UpperLower, UpperLower}
//
// The constant UpperLower has an otherwise impossible delta value.
type CaseRange struct {
	Lo    uint32
	Hi    uint32
	Delta [MaxCase]rune
}

// Indices into the Delta arrays inside CaseRanges for case mapping.
const (
	UpperCase = iota
	LowerCase
	TitleCase
	MaxCase
)

// If the Delta field of a [CaseRange] is UpperLower, it means
// this CaseRange represents a sequence of the form (say)
// [Upper] [Lower] [Upper] [Lower].
const (
	UpperLower = MaxRune + 1 // (Cannot be a valid delta.)
)

// linearMax is the maximum size table for linear search for non-Latin1 rune.
// Derived by running 'go test -calibrate'.
const linearMax = 18

// is16 reports whether r is in the sorted slice of 16-bit ranges.
//
//lean:requires forall i int :: 0 <= i && i < len(ranges) ==> ranges[i].Stride != 0
func is16(ranges []Range16, r uint16) bool {
	if len(ranges) <= linearMax || r <= MaxLatin1 {
		for i := range ranges {
			range_ := ranges[i]
			if r < range_.Lo {
				return false
			}
			if r <= range_.Hi {
				return range_.Stride == 1 || (r-range_.Lo)%range_.Stride == 0
			}
		}
		return false
	}

	// binary search over ranges
	lo := 0
	hi := len(ranges)
	//lean:invariant 0 <= lo && lo <= hi && hi <= len(ranges)
	//lean:decreases hi - lo
	for lo < hi {
		m := int(uint(lo+hi) >> 1)
		range_ := ranges[m]
		if range_.Lo <= r && r <= range_.Hi {
			return range_.Stride == 1 || (r-range_.Lo)%range_.Stride == 0
		}
		if r < range_.Lo {
			hi = m
		} else {
			lo = m + 1
		}
	}
	return false
}

// is32 reports whether r is in the sorted slice of 32-bit ranges.
//
//lean:requires forall i int :: 0 <= i && i < len(ranges) ==> ranges[i].Stride != 0
func is32(ranges []Range32, r uint32) bool {
	if len(ranges) <= linearMax {
		for i := range ranges {
			range_ := ranges[i]
			if r < range_.Lo {
				return false
			}
			if r <= range_.Hi {
				return range_.Stride == 1 || (r-range_.Lo)%range_.Stride == 0
			}
		}
		return false
	}

	// binary search over ranges
	lo := 0
	hi := len(ranges)
	//lean:invariant 0 <= lo && lo <= hi && hi <= len(ranges)
	//lean:decreases hi - lo
	for lo < hi {
		m := int(uint(lo+hi) >> 1)
		range_ := ranges[m]
		if range_.Lo <= r && r <= range_.Hi {
			return range_.Stride == 1 || (r-range_.Lo)%range_.Stride == 0
		}
		if r < range_.Lo {
			hi = m
		} else {
			lo = m + 1
		}
	}
	return false
}

// is reports whether the rune is in the specified table of ranges.
//
//lean:requires forall i int :: 0 <= i && i < len(rangeTab.R16) ==> rangeTab.R16[i].Stride != 0
//lean:requires forall i int :: 0 <= i && i < len(rangeTab.R32) ==> rangeTab.R32[i].Stride != 0
func is(rangeTab RangeTable, r rune) bool {
	r16 := rangeTab.R16
	// Compare as uint32 to correctly handle negative runes.
	if len(r16) > 0 && uint32(r) <= uint32(r16[len(r16)-1].Hi) {
		return is16(r16, uint16(r))
	}
	r32 := rangeTab.R32
	if len(r32) > 0 && r >= rune(r32[0].Lo) {
		return is32(r32, uint32(r))
	}
	return false
}

//lean:requires 0 <= rangeTab.LatinOffset
//lean:requires forall i int :: 0 <= i && i < len(rangeTab.R16) ==> rangeTab.R16[i].Stride != 0
//lean:requires forall i int :: 0 <= i && i < len(rangeTab.R32) ==> rangeTab.R32[i].Stride != 0
func isExcludingLatin(rangeTab RangeTable, r rune) bool {
	r16 := rangeTab.R16
	// Compare as uint32 to correctly handle negative runes.
	if off := rangeTab.LatinOffset; len(r16) > off && uint32(r) <= uint32(r16[len(r16)-1].Hi) {
		return is16(r16[off:], uint16(r))
	}
	r32 := rangeTab.R32
	if len(r32) > 0 && r >= rune(r32[0].Lo) {
		return is32(r32, uint32(r))
	}
	return false
}

// IsUpper reports whether the rune is an upper case letter.
//
//lean:ensures 0 <= r && r <= 127 ==> result == (65 <= r && r <= 90)
func IsUpper(r rune) bool {
	// See comment in IsGraphic.
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pLmask == pLu
	}
	return isExcludingLatin(_Lu, r)
}

// IsLower reports whether the rune is a lower case letter.
//
//lean:ensures 0 <= r && r <= 127 ==> result == (97 <= r && r <= 122)
func IsLower(r rune) bool {
	// See comment in IsGraphic.
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pLmask == pLl
	}
	return isExcludingLatin(_Ll, r)
}

// lookupCaseRange returns the index of the CaseRange mapping for rune r,
// or -1 if no mapping exists for r.
//
//lean:ensures -1 <= result && result < len(caseRange)
func lookupCaseRange(r rune, caseRange []CaseRange) int {
	// binary search over ranges
	lo := 0
	hi := len(caseRange)
	//lean:invariant 0 <= lo && lo <= hi && hi <= len(caseRange)
	//lean:decreases hi - lo
	for lo < hi {
		m := int(uint(lo+hi) >> 1)
		cr := caseRange[m]
		if rune(cr.Lo) <= r && r <= rune(cr.Hi) {
			return m
		}
		if r < rune(cr.Lo) {
			hi = m
		} else {
			lo = m + 1
		}
	}
	return -1
}

// convertCase converts r to _case using CaseRange cr.
//
//lean:requires 0 <= _case && _case < MaxCase
//lean:requires len(cr.Delta) == MaxCase
func convertCase(_case int, r rune, cr CaseRange) rune {
	delta := cr.Delta[_case]
	if delta > MaxRune {
		// In an Upper-Lower sequence, which always starts with
		// an UpperCase letter, the real deltas always look like:
		//	{0, 1, 0}    UpperCase (Lower is next)
		//	{-1, 0, -1}  LowerCase (Upper, Title are previous)
		// The characters at even offsets from the beginning of the
		// sequence are upper case; the ones at odd offsets are lower.
		// The correct mapping can be done by clearing or setting the low
		// bit in the sequence offset.
		// The constants UpperCase and TitleCase are even while LowerCase
		// is odd so we take the low bit from _case.
		return rune(cr.Lo) + ((r-rune(cr.Lo))&^1 | rune(_case&1))
	}
	return r + delta
}

// to maps the rune using the specified case mapping.
// It additionally reports whether caseRange contained a mapping for r.
//
//lean:requires forall i int :: 0 <= i && i < len(caseRange) ==> len(caseRange[i].Delta) == MaxCase
func to(_case int, r rune, caseRange []CaseRange) (mappedRune rune, foundMapping bool) {
	if _case < 0 || MaxCase <= _case {
		return ReplacementChar, false // as reasonable an error as any
	}
	if i := lookupCaseRange(r, caseRange); i >= 0 {
		return convertCase(_case, r, caseRange[i]), true
	}
	return r, false
}

// To maps the rune to the specified case: [UpperCase], [LowerCase], or [TitleCase].
func To(_case int, r rune) rune {
	r, _ = to(_case, r, _CaseRanges)
	return r
}

// ToUpper maps the rune to upper case.
//
//lean:ensures 97 <= r && r <= 122 ==> result == r - 32
//lean:ensures r <= 127 && !(97 <= r && r <= 122) ==> result == r
func ToUpper(r rune) rune {
	if r <= MaxASCII {
		if 'a' <= r && r <= 'z' {
			r -= 'a' - 'A'
		}
		return r
	}
	return To(UpperCase, r)
}

// ToLower maps the rune to lower case.
//
//lean:ensures 65 <= r && r <= 90 ==> result == r + 32
//lean:ensures r <= 127 && !(65 <= r && r <= 90) ==> result == r
func ToLower(r rune) rune {
	if r <= MaxASCII {
		if 'A' <= r && r <= 'Z' {
			r += 'a' - 'A'
		}
		return r
	}
	return To(LowerCase, r)
}

// IsPrint reports whether the rune is defined as printable by Go. Such
// characters include letters, marks, numbers, punctuation, symbols, and the
// ASCII space character, from categories [L], [M], [N], [P], [S] and the ASCII space
// character. This categorization is the same as [IsGraphic] except that the
// only spacing character is ASCII space, U+0020.
//
//lean:ensures 0 <= r && r <= 127 ==> result == (32 <= r && r <= 126)
func IsPrint(r rune) bool {
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pp != 0
	}
	return is(_L, r) || is(_M, r) || is(_N, r) || is(_P, r) || is(_S, r)
}

// IsLetter reports whether the rune is a letter (category [L]).
//
//lean:ensures 0 <= r && r <= 127 ==> result == ((65 <= r && r <= 90) || (97 <= r && r <= 122))
func IsLetter(r rune) bool {
	// See comment in IsGraphic.
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&(pLmask) != 0
	}
	return isExcludingLatin(_L, r)
}

// IsNumber reports whether the rune is a number (category [N]).
//
//lean:ensures 0 <= r && r <= 127 ==> result == (48 <= r && r <= 57)
func IsNumber(r rune) bool {
	// See comment in IsGraphic.
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pN != 0
	}
	return isExcludingLatin(_N, r)
}

// IsSpace reports whether the rune is a space character as defined
// by Unicode's White Space property; in the Latin-1 space
// this is
//
//	'\t', '\n', '\v', '\f', '\r', ' ', U+0085 (NEL), U+00A0 (NBSP).
//
// Other definitions of spacing characters are set by category
// Z and property [Pattern_White_Space].
//
//lean:ensures 0 <= r && r <= 255 ==> result == ((9 <= r && r <= 13) || r == 32 || r == 133 || r == 160)
func IsSpace(r rune) bool {
	// This property isn't the same as Z; special-case it.
	if uint32(r) <= MaxLatin1 {
		switch r {
		case '\t', '\n', '\v', '\f', '\r', ' ', 0x85, 0xA0:
			return true
		}
		return false
	}
	return isExcludingLatin(_White_Space, r)
}

// IsDigit reports whether the rune is a decimal digit.
//
//lean:ensures r <= 255 ==> result == (48 <= r && r <= 57)
func IsDigit(r rune) bool {
	if r <= MaxLatin1 {
		return '0' <= r && r <= '9'
	}
	return isExcludingLatin(_Nd, r)
}

// IsGraphic reports whether the rune is defined as a Graphic by Unicode.
// Such characters include letters, marks, numbers, punctuation, symbols, and
// spaces, from categories [L], [M], [N], [P], [S], [Zs].
//
//lean:ensures 0 <= r && r <= 127 ==> result == (32 <= r && r <= 126)
func IsGraphic(r rune) bool {
	// We convert to uint32 to avoid the extra test for negative,
	// and in the index we convert to uint8 to avoid the range check.
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pg != 0
	}
	return is(_L, r) || is(_M, r) || is(_N, r) || is(_P, r) || is(_S, r) || is(_Zs, r)
}

// IsControl reports whether the rune is a control character.
// The [C] ([Other]) Unicode category includes more code points
// such as surrogates; use [Is](C, r) to test for them.
//
//lean:ensures 0 <= r && r <= 127 ==> result == (r <= 31 || r == 127)
//lean:ensures r < 0 || r > 255 ==> !result
func IsControl(r rune) bool {
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pC != 0
	}
	// All control characters are < MaxLatin1.
	return false
}

// IsMark reports whether the rune is a mark character (category [M]).
func IsMark(r rune) bool {
	// There are no mark characters in Latin-1.
	return isExcludingLatin(_M, r)
}

// IsPunct reports whether the rune is a Unicode punctuation character
// (category [P]).
//
//lean:ensures 0 <= r && r <= 127 ==> result == ((33 <= r && r <= 35) || (37 <= r && r <= 42) || (44 <= r && r <= 47) || r == 58 || r == 59 || r == 63 || r == 64 || (91 <= r && r <= 93) || r == 95 || r == 123 || r == 125)
func IsPunct(r rune) bool {
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pP != 0
	}
	return is(_P, r)
}

// IsSymbol reports whether the rune is a symbolic character.
//
//lean:ensures 0 <= r && r <= 127 ==> result == (r == 36 || r == 43 || (60 <= r && r <= 62) || r == 94 || r == 96 || r == 124 || r == 126)
func IsSymbol(r rune) bool {
	if uint32(r) <= MaxLatin1 {
		return properties[uint8(r)]&pS != 0
	}
	return isExcludingLatin(_S, r)
}

// IsTitle reports whether the rune is a title case letter.
//
//lean:ensures r <= 255 ==> !result
func IsTitle(r rune) bool {
	if r <= MaxLatin1 {
		return false
	}
	return isExcludingLatin(_Lt, r)
}

// ToTitle maps the rune to title case.
//
//lean:ensures 97 <= r && r <= 122 ==> result == r - 32
//lean:ensures r <= 127 && !(97 <= r && r <= 122) ==> result == r
func ToTitle(r rune) rune {
	if r <= MaxASCII {
		if 'a' <= r && r <= 'z' { // title case is upper case for ASCII
			r -= 'a' - 'A'
		}
		return r
	}
	return To(TitleCase, r)
}
