package main

var derived = base + 1
var base = 10
var initFlag int

func init() {
	initFlag = 100
}

func packageInitOrder() int {
	return derived + initFlag
}

var (
	third  = second * 2
	second = first + 1
	first  = 5
	table  = [3]int{third, second, first}
)

func useTable() int {
	return table[0]
}
