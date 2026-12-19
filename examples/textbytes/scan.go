package textbytes

import "bufio"

// ScanLine reports the bytes consumed and the token without its line ending.
//
//lean:ensures 0 <= result0 && result0 <= len(data)
//lean:ensures result2
func ScanLine(data []byte, eof bool) (int, string, bool) {
	n, token, err := bufio.ScanLines(data, eof)
	return n, string(token), err == nil
}

// ScanByte waits for input on an empty buffer before EOF, as Scanner does.
//
//lean:ensures 0 <= result0 && result0 <= len(data)
//lean:ensures result2
func ScanByte(data []byte, eof bool) (int, string, bool) {
	if len(data) == 0 && !eof {
		return 0, "", true
	}
	n, token, err := bufio.ScanBytes(data, eof)
	return n, string(token), err == nil
}

// ScanRune waits for input on an empty buffer before EOF, as Scanner does.
//
//lean:ensures 0 <= result0 && result0 <= len(data) && result0 <= 4
//lean:ensures result2
func ScanRune(data []byte, eof bool) (int, string, bool) {
	if len(data) == 0 && !eof {
		return 0, "", true
	}
	n, token, err := bufio.ScanRunes(data, eof)
	return n, string(token), err == nil
}

// ScanWord reports the first complete word and the byte count to discard.
//
//lean:ensures 0 <= result0 && result0 <= len(data)
//lean:ensures len(result1) <= result0 && result2
func ScanWord(data []byte, eof bool) (int, string, bool) {
	n, token, err := bufio.ScanWords(data, eof)
	return n, string(token), err == nil
}
