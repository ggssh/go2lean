package main

func Count[K comparable, V any](m map[K]V) int { return len(m) }

func F() int {
	m := map[any]int{}
	return Count(m)
}

func G() int {
	return Count(map[int]int{1: 2})
}

func mapInterfaceKey() int {
	m := map[any]int{
		1:   10,
		"1": 20,
	}
	return len(m)*100 + m[1] + m["1"]
}
