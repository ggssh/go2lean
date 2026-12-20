#!/usr/bin/env bash
# Run the programs of OathTech/golean through the translator (issue #301).
#
# OathTech/golean (Apache-2.0, https://github.com/OathTech/golean) has about
# 2,000 small Go programs under Corpus/coverage/exec/<area>/<case>/main.go,
# with the outputs of `go run` in cases.tsv. This script does not copy them
# into this repository: it fetches the pinned commit below, and for each
# program that has a cases.tsv:
#   1. copies it to a scratch module (package main becomes package prog, and
#      func main becomes func entry, because the harness of run-diff has its
#      own main);
#   2. runs go2lean run-diff: it translates the package, runs each function in
#      Go and in the Lean model on the same inputs, and compares the results
#      (values, panics, and the output of print and fmt where modelled);
#   3. sorts the program into one of five counts:
#        agree          every function gives the same result in Go and Lean
#        agree-unknown  no call differs, but some results are of a model that
#                       is opaque (a placeholder: a text that fmt.Errorf or
#                       strings.ToLower is not known to give, the bits of a
#                       NaN): run-diff does not compare them ("with a result
#                       that the model does not know"). Not a pass of the
#                       model, and not a difference either (issue #424)
#        nondeterministic  like differ, but each function that differs is one
#                       that the corpus declares nondeterministic (lane
#                       membership, feature nondet): Go admits several results
#                       and run-diff compares one sample with the one result of
#                       the model. Not a soundness signal by itself: a proof
#                       about such a function holds for each order (the range
#                       order of a map is opaque in the proofs)
#        differ         at least one function gives different results: a
#                       candidate unsound translation, to check by hand
#        not translated gen or run-diff refuses the program; the reason is the
#                       first line of its message
# The result of each program is a line "area/case<TAB>status<TAB>detail" in
# $GOLEAN_OUT/results.tsv (default: a temporary directory, printed at the end).
# The programs that agree are listed in corpus/golean/pass.txt when you pass
# --update, and those that agree-unknown in corpus/golean/unknown.txt.
#
# Usage: scripts/golean-corpus.sh [--update] [area/case ...]
#   make golean-corpus             all programs (slow; not a part of make test)
#   GOLEAN_JOBS=8                  parallel jobs (default 4)
#   GOLEAN_SRC=dir                 an existing checkout of OathTech/golean
#   GOLEAN_OUT=dir                 keep the scratch modules and logs there
#
# Build the library first (cd lean && lake build); make golean-corpus does.
# Programs that need a newer Go than the local one fail to build and count as
# not translated.
set -euo pipefail

GOLEAN_COMMIT=d2f88c7a3b93438e793fd528560f73dc852cfbc5
root=$(cd "$(dirname "$0")/.." && pwd)

if [ "${1:-}" = "--one" ]; then
	name=$2
	src=$3
	out=$4
	go2lean=$5
	prog="$out/work/$name"
	rm -rf "$prog"
	mkdir -p "$prog"
	cp -R "$src/Corpus/coverage/exec/$name/." "$prog/"
	rm -f "$prog/cases.tsv"
	printf 'module golean/prog\n\ngo 1.24\n' > "$prog/go.mod"
	for f in "$prog"/*.go; do
		sed -i -e 's/^package main$/package prog/' -e 's/^func main()/func entry()/' "$f"
	done
	log="$out/logs/$(echo "$name" | tr / _).log"
	mkdir -p "$out/logs" "$out/coverage"
	status=0
	(cd "$prog" && timeout "${GOLEAN_TIMEOUT:-300}" "$go2lean" run-diff -lean "$root" -coverage-tsv "$out/coverage/$(echo "$name" | tr / _).tsv" . > "$log" 2>&1) || status=$?
	first=$(grep -m1 -v '^$' "$log" | cut -c1-200 || true)
	if [ "$status" -eq 0 ] && echo "$first" | grep -q ', 0 with different results$'; then
		printf '%s\tagree\t%s\n' "$name" "${first#*: }"
	elif [ "$status" -eq 0 ] && echo "$first" | grep -q ', 0 with different results, [0-9]* with a result that the model does not know$'; then
		# No call differs, but some results are of a model that is opaque (a
		# placeholder) and were not compared: not "agree" (issue #424).
		printf '%s\tagree-unknown\t%s\n' "$name" "${first#*: }"
	elif echo "$first" | grep -q '^\.: [0-9]* calls, [0-9]* with different results\(, [0-9]* with a result that the model does not know\)\?$'; then
		# A program whose differing functions are all declared nondeterministic by
		# the corpus (lane "membership", feature "nondet" in cases.tsv: Go admits
		# several results, as for the first key of a range over a map) is
		# classified nondeterministic, not differ: one Lean result of the admitted
		# set is not a disagreement. Any other differing function stays differ.
		differing=$(sed -n 's/^  \([A-Za-z0-9_]*\)(.*/\1/p' "$log" | sort -u)
		declared=$(awk -F'\t' 'FNR > 1 && $1 !~ /^#/ && $7 == "membership" && $6 ~ /(^|,)nondet(,|$)/ { print $2 }' "$src/Corpus/coverage/exec/$name/cases.tsv" | sort -u)
		if [ -n "$differing" ] && [ -z "$(comm -23 <(echo "$differing") <(echo "$declared"))" ]; then
			printf '%s\tnondeterministic\t%s\n' "$name" "${first#*: }"
		else
			printf '%s\tdiffer\t%s\n' "$name" "${first#*: }"
		fi
	elif [ "$status" -eq 124 ]; then
		printf '%s\tnot translated\ttimeout\n' "$name"
	else
		# The reason: the first line that is not a path prefix alone.
		reason=$(grep -m1 -E 'error|unsupported|not supported|cannot|no model|exit status' "$log" | cut -c1-200 || true)
		printf '%s\tnot translated\t%s\n' "$name" "${reason:-$first}"
	fi
	exit 0
fi

update=0
if [ "${1:-}" = "--update" ]; then
	update=1
	shift
fi

out=${GOLEAN_OUT:-$(mktemp -d)}
mkdir -p "$out"
src=${GOLEAN_SRC:-$out/golean}
if [ ! -d "$src/Corpus" ]; then
	rm -rf "$src"
	git init -q "$src"
	git -C "$src" fetch -q --depth 1 https://github.com/OathTech/golean "$GOLEAN_COMMIT"
	git -C "$src" checkout -q FETCH_HEAD
fi
echo "golean at $(git -C "$src" rev-parse --short=8 HEAD 2>/dev/null || echo "$GOLEAN_COMMIT"), output in $out"

go2lean="$out/go2lean"
(cd "$root" && go build -o "$go2lean" ./cmd/go2lean)

if [ $# -gt 0 ]; then
	names=("$@")
else
	mapfile -t names < <(cd "$src/Corpus/coverage/exec" && find . -name cases.tsv | sed -e 's|^\./||' -e 's|/cases.tsv$||' | sort)
fi

: > "$out/results.tsv"
printf '%s\n' "${names[@]}" | xargs -P "${GOLEAN_JOBS:-4}" -I{} "$BASH" "$0" --one {} "$src" "$out" "$go2lean" >> "$out/results.tsv"
sort -o "$out/results.tsv" "$out/results.tsv"

# The calls of each std model that run-diff compared with Go, that reached an
# opaque value (not compared), or that differed, added over all the programs
# (issue #441). scripts/corpus-regress.sh compares this file with the
# checked-in corpus/golean/coverage.tsv.
if ls "$out"/coverage/*.tsv > /dev/null 2>&1; then
	"$go2lean" coverage -q -write "$out/coverage.tsv" -comment "Per-model run-diff coverage of the programs of OathTech/golean at ${GOLEAN_COMMIT:0:8}, summed (scripts/golean-corpus.sh)." "$out"/coverage/*.tsv
fi
if [ -s "$out/coverage.tsv" ]; then
	echo
	echo "== per-model coverage (coverage.tsv; model, reached, compared, unknown, differed)"
	grep -v '^#' "$out/coverage.tsv"
fi

echo
echo "== golean corpus summary ($(wc -l < "$out/results.tsv") programs)"
cut -f2 "$out/results.tsv" | sort | uniq -c
echo
echo "== why programs are not translated (first line of the message)"
awk -F'\t' '$2 == "not translated" { print $3 }' "$out/results.tsv" | sed -E 's/[0-9]+:[0-9]+/N:N/g; s|/[^ ]*/||g' | sort | uniq -c | sort -rn | awk "NR <= 25"
echo
echo "== programs that agree on every result they can decide, with results that the model does not know (agree-unknown)"
awk -F'\t' '$2 == "agree-unknown" { print "  " $1 ": " $3 }' "$out/results.tsv"
echo
echo "== programs that are nondeterministic in Go (declared by the corpus)"
awk -F'\t' '$2 == "nondeterministic" { print "  " $1 ": " $3 }' "$out/results.tsv"
echo
echo "== programs that differ"
awk -F'\t' '$2 == "differ" { print "  " $1 ": " $3 }' "$out/results.tsv"

if [ "$update" -eq 1 ]; then
	{
		echo "# Programs of OathTech/golean at ${GOLEAN_COMMIT:0:8} that agree in Go and in the Lean model (scripts/golean-corpus.sh --update)."
		awk -F'\t' '$2 == "agree" { print $1 }' "$out/results.tsv"
	} > "$root/corpus/golean/pass.txt"
	echo "wrote corpus/golean/pass.txt"
	{
		echo "# Programs of OathTech/golean at ${GOLEAN_COMMIT:0:8} with no different result, and some results that the model does not know (status agree-unknown of scripts/golean-corpus.sh --update). They are not in pass.txt: part of what they print is not compared. Each must stay agree or agree-unknown."
		awk -F'\t' '$2 == "agree-unknown" { print $1 }' "$out/results.tsv"
	} > "$root/corpus/golean/unknown.txt"
	echo "wrote corpus/golean/unknown.txt"
	if [ -s "$out/coverage.tsv" ]; then
		"$go2lean" coverage -q -write "$root/corpus/golean/coverage.tsv" -comment "Per-model run-diff coverage of the programs of OathTech/golean at ${GOLEAN_COMMIT:0:8}, summed over all the programs: model, calls that reached it, compared with Go, unknown (an opaque value: not compared), differed. scripts/golean-corpus.sh --update writes it; scripts/corpus-regress.sh fails if a model has fewer compared calls." "$out/coverage.tsv"
		echo "wrote corpus/golean/coverage.tsv"
	fi
fi
echo "results: $out/results.tsv"
