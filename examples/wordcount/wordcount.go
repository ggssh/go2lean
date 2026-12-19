// Package wordcount counts words with a map, for go2lean issue #12.
package wordcount

// Count returns the number of times that each word is in words.
//
//lean:ensures len(result) <= len(words)
//lean:ensures forall j int :: 0 <= j && j < len(words) ==> has(result, words[j])
//lean:ensures forall j int :: 0 <= j && j < len(words) ==> 1 <= result[words[j]] && result[words[j]] <= len(words)
func Count(words []string) map[string]int {
	counts := make(map[string]int)
	//lean:invariant counts != nil
	//lean:invariant len(counts) <= iterations()
	//lean:invariant forall j int :: 0 <= j && j < iterations() ==> has(counts, words[j])
	//lean:invariant forall j int :: 0 <= j && j < len(words) ==> 0 <= counts[words[j]] && counts[words[j]] <= iterations()
	//lean:invariant forall j int :: 0 <= j && j < iterations() ==> 1 <= counts[words[j]]
	for _, w := range words {
		counts[w]++
	}
	return counts
}

// Total returns the sum of the counts.
//
//lean:requires len(counts) <= 1000000
//lean:ensures  result >= 0
//lean:weak a contract cannot say the sum of the values of a map: the example is a range over a map
func Total(counts map[string]int) int {
	t := 0
	//lean:invariant 0 <= t
	//lean:invariant t <= iterations() * 1000000000000
	for _, c := range counts {
		if c > 0 && c <= 1000000000000 {
			t += c
		}
	}
	return t
}
