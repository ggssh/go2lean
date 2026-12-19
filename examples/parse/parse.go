// Package parse has functions on strings that return errors, for go2lean
// issue #12.
package parse

import "errors"

// Digit returns the value of a string of one decimal digit, or an error.
//
//lean:ensures (err == nil) == (len(s) == 1 && 48 <= s[0] && s[0] <= 57)
//lean:ensures err == nil ==> 0 <= d && d <= 9
//lean:ensures err == nil ==> d == int(s[0]) - 48
func Digit(s string) (d int, err error) {
	if len(s) != 1 {
		return 0, errors.New("not one character")
	}
	c := s[0]
	if c < '0' || c > '9' {
		return 0, errors.New("not a digit")
	}
	return int(c - '0'), nil
}

// DigitSum returns the sum of the decimal digits of s, or an error if s has
// a byte that is not a digit. The limit on len(s) is necessary: for a string
// of about 2^60 digits, the sum overflows.
//
//lean:requires len(s) <= 1000000000000
//lean:ensures  (err == nil) == (forall j int :: 0 <= j && j < len(s) ==> 48 <= s[j] && s[j] <= 57)
//lean:ensures  err == nil && len(s) == 1 ==> sum == int(s[0]) - 48
func DigitSum(s string) (sum int, err error) {
	ok := true
	//lean:invariant 0 <= i && i <= len(s)
	//lean:invariant 0 <= sum && sum <= 9*i
	//lean:invariant ok == (forall j int :: 0 <= j && j < i ==> 48 <= s[j] && s[j] <= 57)
	//lean:invariant ok && i == 1 ==> sum == int(s[0]) - 48
	//lean:decreases len(s) - i
	for i := 0; i < len(s) && ok; i++ {
		c := s[i]
		if c < '0' || c > '9' {
			ok = false
		} else {
			sum += int(c - '0')
		}
	}
	if !ok {
		return 0, errors.New("not a digit")
	}
	return sum, nil
}

// Describe gives the text of an error, or "ok".
//
//lean:ensures err == nil ==> result == "ok"
//lean:weak a contract cannot call err.Error(), so it says nothing of the text of an error
func Describe(err error) string {
	if err == nil {
		return "ok"
	}
	return err.Error()
}

// MustDigit is Digit, but it panics on an error.
//
//lean:may_panic
//lean:ensures 0 <= result && result <= 9
func MustDigit(s string) int {
	d, err := Digit(s)
	if err != nil {
		panic("not a digit")
	}
	return d
}

// Vowels returns the number of the runes a, e, i, o and u in s.
//
//lean:ensures result >= 0
//lean:weak a contract cannot count the runes of a string that are vowels: the example is a range over a string
func Vowels(s string) int {
	n := 0
	//lean:invariant 0 <= n && n <= iterations()
	for _, r := range s {
		switch r {
		case 'a', 'e', 'i', 'o', 'u':
			n++
		}
	}
	return n
}
