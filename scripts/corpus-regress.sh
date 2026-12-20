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
#
# A program that agrees on every call it can decide but has results that the
# model does not know has the status agree-unknown (issue #424). It is not a
# pass: it cannot be listed in <pass.txt>. If unknown.txt exists beside
# <pass.txt>, its programs must stay agree or agree-unknown (never differ, not
# translated or missing), so that completeness (agree) and soundness (no
# differ) are both visible. The number of agree-unknown programs is printed.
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
unk=$(dirname "$pass")/unknown.txt
unknown_regressed=
unknown_listed=0
if [ -f "$unk" ]; then
	unknown_listed=$(grep -c -v -e '^#' -e '^$' "$unk" || true)
	unknown_regressed=$(awk -F'\t' '
		NR == FNR { if ($0 !~ /^#/ && $0 != "") want[$0] = 1; next }
		{ status[$1] = $2; detail[$1] = $3 }
		END {
			for (p in want) {
				s = (p in status) ? status[p] : "missing from the results"
				if (s != "agree" && s != "agree-unknown") printf "  %s: %s %s\n", p, s, detail[p]
			}
		}
	' "$unk" "$results" | sort)
fi
new=$(awk -F'\t' 'NR == FNR { if ($0 !~ /^#/) have[$0] = 1; next } $2 == "agree" && !($1 in have) { print "  " $1 }' "$pass" "$results" | sort)

aunk=$(awk -F'\t' '$2 == "agree-unknown"' "$results" | wc -l)
echo "$name: $agree agree now, $listed listed in $pass; $aunk agree-unknown (no difference, some results not known to the model), $unknown_listed listed in $unk"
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
if [ -n "$unknown_regressed" ]; then
	echo "::error title=$name regressed::$(echo "$unknown_regressed" | wc -l) program(s) listed in $unk no longer agree"
	echo "$name: REGRESSED, listed in $unk but now differ, are not translated or are missing:"
	echo "$unknown_regressed"
	exit 1
fi
echo "$name: no regression"

# Per-model coverage (issue #441): the models that compared calls with Go in
# <dir of pass.txt>/coverage.tsv must still compare at least as many, and no
# model may have a call that differs. A model that was exact and is opaque now
# fails here even if every program still agrees-unknown. To accept a loss on
# purpose, run the runner with --update and commit coverage.tsv in the PR.
cov=$(dirname "$pass")/coverage.tsv
now=$(dirname "$results")/coverage.tsv
if [ -f "$cov" ]; then
	if [ ! -s "$now" ]; then
		echo "::error title=$name coverage::no $now: run-diff wrote no per-model coverage"
		exit 1
	fi
	bin=${GO2LEAN:-$(dirname "$results")/go2lean}
	if [ ! -x "$bin" ]; then
		bin=$(mktemp -d)/go2lean
		(cd "$(dirname "$0")/.." && go build -o "$bin" ./cmd/go2lean)
	fi
	if ! "$bin" coverage -q -baseline "$cov" "$now"; then
		echo "::error title=$name coverage regressed::a std model compares fewer calls with Go than in $cov"
		exit 1
	fi
else
	echo "$name: no $cov yet: per-model coverage is not enforced (run the runner with --update)"
fi
