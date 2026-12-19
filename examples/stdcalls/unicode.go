package stdcalls

import "unicode"

// IsIdentStart tells if r can start a Go identifier.
//
//lean:ensures 0 <= r && r <= 127 ==> result == ((65 <= r && r <= 90) || (97 <= r && r <= 122) || r == 95)
func IsIdentStart(r rune) bool {
	return unicode.IsLetter(r) || r == '_'
}

// IsDecimal tells if r is a decimal digit.
//
//lean:ensures r <= 255 ==> result == (48 <= r && r <= 57)
func IsDecimal(r rune) bool {
	return unicode.IsDigit(r)
}

// IsBlank tells if r is white space.
//
//lean:ensures 0 <= r && r <= 255 ==> result == ((9 <= r && r <= 13) || r == 32 || r == 133 || r == 160)
func IsBlank(r rune) bool {
	return unicode.IsSpace(r)
}

// Upper maps r to upper case.
//
//lean:ensures 97 <= r && r <= 122 ==> result == r - 32
//lean:ensures r <= 127 && !(97 <= r && r <= 122) ==> result == r
func Upper(r rune) rune {
	return unicode.ToUpper(r)
}

// Lower maps r to lower case.
//
//lean:ensures 65 <= r && r <= 90 ==> result == r + 32
//lean:ensures r <= 127 && !(65 <= r && r <= 90) ==> result == r
func Lower(r rune) rune {
	return unicode.ToLower(r)
}

// Title maps r to title case.
func Title(r rune) rune {
	return unicode.To(unicode.TitleCase, r)
}

// Kind gives 1 for an upper case letter, 2 for a lower case letter, 3 for a
// number, 4 for another printable rune, and 0 for the other runes.
//
//lean:ensures 0 <= result && result <= 4
//lean:ensures 65 <= r && r <= 90 ==> result == 1
//lean:ensures 97 <= r && r <= 122 ==> result == 2
//lean:ensures 48 <= r && r <= 57 ==> result == 3
//lean:ensures 0 <= r && r < 32 ==> result == 0
func Kind(r rune) int {
	if unicode.IsUpper(r) {
		return 1
	}
	if unicode.IsLower(r) {
		return 2
	}
	if unicode.IsNumber(r) {
		return 3
	}
	if unicode.IsPrint(r) {
		return 4
	}
	return 0
}

// Class gives 1 for a control rune, 2 for punctuation, 3 for a symbol, 4 for
// a mark, 5 for a title case letter, 6 for another graphic rune, and 0 for
// the other runes.
//
//lean:ensures 0 <= result && result <= 6
//lean:ensures 0 <= r && r < 32 ==> result == 1
//lean:ensures r == 33 || r == 44 || r == 46 || r == 63 ==> result == 2
//lean:ensures r == 43 || r == 60 || r == 61 || r == 62 ==> result == 3
func Class(r rune) int {
	switch {
	case unicode.IsControl(r):
		return 1
	case unicode.IsPunct(r):
		return 2
	case unicode.IsSymbol(r):
		return 3
	case unicode.IsMark(r):
		return 4
	case unicode.IsTitle(r):
		return 5
	case unicode.IsGraphic(r):
		return 6
	}
	return 0
}

// TitleOf maps r to title case with unicode.ToTitle.
//
//lean:ensures 97 <= r && r <= 122 ==> result == r - 32
//lean:ensures r <= 127 && !(97 <= r && r <= 122) ==> result == r
func TitleOf(r rune) rune {
	return unicode.ToTitle(r)
}
