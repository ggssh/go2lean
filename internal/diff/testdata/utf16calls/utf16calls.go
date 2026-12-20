package utf16calls

import "unicode/utf16"

func Pair(r1, r2 int32) int32 {
	return utf16.DecodeRune(r1, r2)
}

func Pair16(hi, lo uint16) rune {
	return utf16.DecodeRune(rune(hi), rune(lo))
}

func Surrogates(i int32) int32 {
	return utf16.DecodeRune(0xD800+i%2048, 0xDC00+(i/2048)%2048)
}

func Dropped(r1, r2 int32) int32 {
	utf16.DecodeRune(r1, r2)
	return r1
}
