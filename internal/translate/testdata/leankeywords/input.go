package p

// Go names that are tokens of Lean (issue #364): matches, using and extends
// are keywords of Lean, and λ is the token of fun. The model writes each of
// them in «», and the contracts name them as Go does.

type extends struct {
	matches int
	using   int
	λ       int
}

//lean:ensures result >= 0
func Local(s string) int {
	matches := []string{s}
	return len(matches)
}

//lean:requires matches >= 0
//lean:ensures result >= 0
func Param(matches int) int { return max(matches, 0) }

//lean:ensures result >= 0 && t.matches >= 0
func Field(t extends) int { return max(t.matches+t.using+t.λ, 0) }

//lean:ensures result >= 0
func Range(xs []int) int {
	n := 0
	for _, matches := range xs {
		if matches > 0 {
			n++
		}
	}
	return n
}

// using is a function of the package, and so are the names of its parameters.
func using(at, λ int) int {
	if at < 0 || λ < 0 {
		return 0
	}
	return 1
}

// Two Go names that must stay two Lean names: matches and matches_1 (the name
// that the model gives to the second of two variables matches), and λ, λ_1.
func Collide(matches, matches_1 int) int {
	if matches > matches_1 {
		matches := matches_1
		return matches
	}
	λ, λ_1 := matches, matches_1
	return using(λ, λ_1)
}

// rec is not a token of Lean, but `let rec x` starts a recursive definition
// (issue #631), so a variable, a parameter and a field named rec are in «».
type recs struct{ rec int }

func Rec(rec int) int {
	r := recs{rec: rec + 1}
	if rec > 0 {
		rec := r.rec
		return rec
	}
	return r.rec
}
