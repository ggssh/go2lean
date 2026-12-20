#!/usr/bin/env bash
# Compare the results of a corpus run with its pass list (issue #301).
#
# Usage: scripts/corpus-regress.sh <name> <pass.txt> <results.tsv>
#
# results.tsv has the lines "program<TAB>status<TAB>detail" that
# scripts/golean-corpus.sh and scripts/goose-semantics.sh write. Each program
# in pass.txt (lines that start with # are comments) must have the status
# agree. Exit status 1, with the list of the programs that regressed and why,
# if one does not. Programs that agree and are not listed are only reported:
# add them with --update of the runner, in a PR.
set -euo pipefail

name=$1
pass=$2
results=$3

if [ ! -s "$results" ]; then
	echo "::error title=$name::no results in $results: the run did not finish"
	exit 1
fi

regressed=$(awk -F'\t' '
	NR == FNR { if ($0 !~ /^#/ && $0 != "") want[$0] = 1; next }
	{ status[$1] = $2; detail[$1] = $3 }
	END {
		for (p in want) {
			s = (p in status) ? status[p] : "missing from the results"
			if (s != "agree") printf "  %s: %s %s\n", p, s, detail[p]
		}
	}
' "$pass" "$results" | sort)
listed=$(grep -c -v -e '^#' -e '^$' "$pass" || true)
agree=$(awk -F'\t' '$2 == "agree"' "$results" | wc -l)
new=$(awk -F'\t' 'NR == FNR { if ($0 !~ /^#/) have[$0] = 1; next } $2 == "agree" && !($1 in have) { print "  " $1 }' "$pass" "$results" | sort)

echo "$name: $agree agree now, $listed listed in $pass"
if [ -n "$new" ]; then
	echo "$name: agree and not yet listed (run the runner with --update in a PR):"
	echo "$new"
fi
if [ -n "$regressed" ]; then
	echo "::error title=$name regressed::$(echo "$regressed" | wc -l) program(s) listed in $pass no longer agree"
	echo "$name: REGRESSED, listed in $pass but no longer agree in Go and Lean:"
	echo "$regressed"
	exit 1
fi
echo "$name: no regression"
