package utf16

import "unicode/utf16"

func Pair(r1, r2 rune) rune {
	return utf16.DecodeRune(r1, r2)
}

func Surrogates(i int32) rune {
	return utf16.DecodeRune(0xD800+i%2048, 0xDC00+(i/2048)%2048)
}

func Dropped(r1, r2 rune) int {
	utf16.DecodeRune(r1, r2)
	return 1
}
