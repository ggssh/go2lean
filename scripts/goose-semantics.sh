#!/usr/bin/env bash
# Run Goose's semantics tests through the translator (issue #302).
#
# goose-lang/goose (MIT, https://github.com/goose-lang/goose) has the files of
# testdata/examples/semantics: Go functions, and tests `testXxx() bool` that
# Go answers `true`. This script does not copy them into this repository: it
# fetches the pinned commit below, and for each file (the files do not depend
# on each other, except interfaces_complex.go, which needs interfaces.go, so
# each file is a package by itself, and a file that does not compile alone
# counts as not translated):
#   1. copies it to a scratch module;
#   2. runs `go test` on a generated test that calls each testXxx function
#      and expects true, the check that Go gives the answer that Goose records;
#   3. runs go2lean run-diff: it translates the package, runs each function
#      (the helpers and the tests) in Go and in the Lean model on the same
#      inputs, and compares the results;
#   4. sorts the file into agree, agree-unknown (no call differs, but some
#      results are of an opaque model and were not compared: issue #424),
#      differ (a candidate unsound translation, to
#      check by hand) or not translated (the first line of the message).
# The result of each file is a line "file<TAB>status<TAB>detail" in
# $GOOSE_OUT/results.tsv. With --update, the files that agree are listed in
# corpus/goose/pass.txt.
#
# Usage: scripts/goose-semantics.sh [--update] [file.go ...]
#   make goose-semantics           all files (slow; not a part of make test)
#   GOOSE_JOBS=4                   parallel jobs (default 2)
#   GOOSE_SRC=dir                  an existing checkout of goose-lang/goose
#   GOOSE_OUT=dir                  keep the scratch modules and logs there
#
# Build the library first (cd lean && lake build); make goose-semantics does.
set -euo pipefail

GOOSE_COMMIT=3be88bbb4982f58e5813b6f0344302d5582c8e8a
root=$(cd "$(dirname "$0")/.." && pwd)
dir=testdata/examples/semantics

if [ "${1:-}" = "--one" ]; then
	name=$2
	src=$3
	out=$4
	go2lean=$5
	base=${name%.go}
	prog="$out/work/$base"
	rm -rf "$prog"
	mkdir -p "$prog" "$out/logs" "$out/coverage"
	cp "$src/$dir/$name" "$prog/"
	# interfaces_complex.go uses the types of interfaces.go.
	if [ "$name" = interfaces_complex.go ]; then
		cp "$src/$dir/interfaces.go" "$prog/"
	fi
	printf 'module goose/semantics\n\ngo 1.24\n' > "$prog/go.mod"
	log="$out/logs/$base.log"
	# The generated test: each testXxx function must give true.
	{
		echo 'package semantics'
		echo 'import "testing"'
		echo 'func TestGooseAll(t *testing.T) {'
		{ grep -hoE '^func (test[A-Za-z0-9_]*)\(\) bool' "$prog"/*.go || true; } | sed -E 's/^func (.*)\(\) bool/\1/' | sort -u |
			while read -r fn; do echo "	if !$fn() { t.Errorf(\"$fn gives false\") }"; done
		echo '}'
	} > "$prog/zz_goose_test.go"
	gostatus=ok
	(cd "$prog" && go test -timeout 5m ./... > "$log.go" 2>&1) || gostatus="go gives false or fails"
	rm -f "$prog/zz_goose_test.go"
	status=0
	(cd "$prog" && timeout "${GOOSE_TIMEOUT:-300}" "$go2lean" run-diff -lean "$root" -coverage-tsv "$out/coverage/$(basename "$name" .go).tsv" . > "$log" 2>&1) || status=$?
	first=$(grep -m1 -v '^$' "$log" | cut -c1-200 || true)
	if [ "$gostatus" != ok ]; then
		printf '%s\tnot translated\t%s: %s\n' "$name" "$gostatus" "$(grep -m1 -E 'gives false|FAIL|error|\.go:' "$log.go" | cut -c1-150)"
	elif [ "$status" -eq 0 ] && echo "$first" | grep -q ', 0 with different results$'; then
		printf '%s\tagree\t%s\n' "$name" "${first#*: }"
	elif [ "$status" -eq 0 ] && echo "$first" | grep -q ', 0 with different results, [0-9]* with a result that the model does not know$'; then
		# No call differs, but some results are of a model that is opaque (a
		# placeholder) and were not compared: not "agree" (issue #424).
		printf '%s\tagree-unknown\t%s\n' "$name" "${first#*: }"
	elif echo "$first" | grep -q '^\.: [0-9]* calls, [0-9]* with different results\(, [0-9]* with a result that the model does not know\)\?$'; then
		printf '%s\tdiffer\t%s\n' "$name" "${first#*: }"
	elif [ "$status" -eq 124 ]; then
		printf '%s\tnot translated\ttimeout\n' "$name"
	else
		reason=$(grep -m1 -E 'error|unsupported|not supported|cannot|no model|exit status|panic|undefined|no required module' "$log" | cut -c1-200 || true)
		printf '%s\tnot translated\t%s\n' "$name" "${reason:-$first}"
	fi
	exit 0
fi

update=0
if [ "${1:-}" = "--update" ]; then
	update=1
	shift
fi

out=${GOOSE_OUT:-$(mktemp -d)}
mkdir -p "$out"
src=${GOOSE_SRC:-$out/goose}
if [ ! -d "$src/$dir" ]; then
	rm -rf "$src"
	git init -q "$src"
	git -C "$src" fetch -q --depth 1 https://github.com/goose-lang/goose "$GOOSE_COMMIT"
	git -C "$src" checkout -q FETCH_HEAD
fi
echo "goose at $(git -C "$src" rev-parse --short=8 HEAD 2>/dev/null || echo "$GOOSE_COMMIT"), output in $out"

go2lean="$out/go2lean"
(cd "$root" && go build -o "$go2lean" ./cmd/go2lean)

if [ $# -gt 0 ]; then
	names=("$@")
else
	mapfile -t names < <(cd "$src/$dir" && ls *.go | grep -v '^generated_test.go$')
fi

: > "$out/results.tsv"
printf '%s\n' "${names[@]}" | xargs -P "${GOOSE_JOBS:-2}" -I{} "$BASH" "$0" --one {} "$src" "$out" "$go2lean" >> "$out/results.tsv"
sort -o "$out/results.tsv" "$out/results.tsv"

# Per-model coverage, summed over the files (issue #441); see golean-corpus.sh.
if ls "$out"/coverage/*.tsv > /dev/null 2>&1; then
	"$go2lean" coverage -q -write "$out/coverage.tsv" -comment "Per-model run-diff coverage of the semantics tests of goose-lang/goose at ${GOOSE_COMMIT:0:8}, summed (scripts/goose-semantics.sh)." "$out"/coverage/*.tsv
fi
if [ -s "$out/coverage.tsv" ]; then
	echo
	echo "== per-model coverage (coverage.tsv; model, reached, compared, unknown, differed)"
	grep -v '^#' "$out/coverage.tsv"
fi

echo
echo "== goose semantics summary ($(wc -l < "$out/results.tsv") files)"
cut -f2 "$out/results.tsv" | sort | uniq -c
echo
cat "$out/results.tsv"

if [ "$update" -eq 1 ]; then
	{
		echo "# Files of goose-lang/goose at ${GOOSE_COMMIT:0:8} (testdata/examples/semantics) that agree in Go and in the Lean model (scripts/goose-semantics.sh --update)."
		awk -F'\t' '$2 == "agree" { print $1 }' "$out/results.tsv"
	} > "$root/corpus/goose/pass.txt"
	echo "wrote corpus/goose/pass.txt"
	if [ -s "$out/coverage.tsv" ]; then
		"$go2lean" coverage -q -write "$root/corpus/goose/coverage.tsv" -comment "Per-model run-diff coverage of the semantics tests of goose-lang/goose at ${GOOSE_COMMIT:0:8}, summed: model, calls that reached it, compared with Go, unknown (not compared), differed. scripts/goose-semantics.sh --update writes it; scripts/corpus-regress.sh fails if a model has fewer compared calls." "$out/coverage.tsv"
		echo "wrote corpus/goose/coverage.tsv"
	fi
fi
echo "results: $out/results.tsv"
