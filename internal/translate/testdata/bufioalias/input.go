package bufioalias

import "bufio"

func Escape(data []byte) []byte {
	_, token, _ := bufio.ScanLines(data, true)
	return token
}

func Mutate(data []byte) {
	_, token, _ := bufio.ScanBytes(data, true)
	if len(token) > 0 {
		token[0] = 1
	}
}

func EscapeRune(data []byte) []byte {
	_, token, _ := bufio.ScanRunes(data, true)
	return token
}

func EscapeWord(data []byte) []byte {
	_, token, _ := bufio.ScanWords(data, true)
	return token
}
