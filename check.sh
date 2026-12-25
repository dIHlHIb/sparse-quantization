#!/bin/sh
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 dIHlHIb
set -eu
cd "$(dirname "$0")"
export CC=cc
export LC_ALL=C
runlean() {
    if [ -n "${LEANQ:-}" ]; then "$LEANQ" lean "$@"
    else lean "$@"
    fi
}
fail() { echo "$*" >&2; exit 1; }
[ "$(cat lean-toolchain)" = leanprover/lean4:v4.19.0 ] || fail "wrong toolchain"
case "$(runlean --version)" in
    "Lean (version 4.19.0,"*) ;;
    *) fail "Lean 4.19.0 required" ;;
esac
set -- lean/*.lean
[ "$#" = 1 ] && [ "$1" = lean/Main.lean ] || fail "unexpected source list"
src=$1
# Reject even unused declarations, custom syntax and alternative evaluation.
bad='sorry|admit|axiom|unsafe|implemented_by|native_decide|notation|syntax|macro|elab|run_tac|extern|opaque|sorryAx|ofReduceBool|ofReduceNat'
if grep -En "(^|[^[:alnum:]_])($bad)([^[:alnum:]_]|$)" "$src"; then
    fail "forbidden source construct"
fi
d=.check.$$
(umask 077 && mkdir "$d") || exit 1
trap 'rm -f "$d"/Proof.lean "$d"/log "$d"/Mutant.lean; rmdir "$d"' EXIT
trap 'exit 1' HUP INT TERM
cp "$src" "$d/Proof.lean"
if ! runlean -j1 "$d/Proof.lean" >"$d/log" 2>&1; then cat "$d/log"; exit 1; fi
cat "$d/log"
# Every public theorem must be printed exactly once. Reject all other output.
awk '
    NR == FNR {
        if ($1 == "theorem") { want["\047Words." $2 "\047"]=1; count++ }
        next
    }
    {
        if (!($1 in want)) exit 1
        delete want[$1]
        sub(/^[^ ]+ /, "")
        if ($0 != "does not depend on any axioms" &&
            $0 != "depends on axioms: [propext]" &&
            $0 != "depends on axioms: [propext, Quot.sound]" &&
            $0 != "depends on axioms: [propext, Classical.choice, Quot.sound]" &&
            $0 != "depends on axioms: [Quot.sound, propext]") exit 1
    }
    END { if (!count) exit 1; for (key in want) exit 1 }
' "$src" "$d/log" || fail "missing proof, warning or unexpected dependency"
mutate() {
    sed "$1" "$src" >"$d/Mutant.lean"
    diffcount=$(diff "$src" "$d/Mutant.lean" | grep -c '^< ' || :)
    [ "$diffcount" = 1 ] || fail "mutation must change one line"
    if runlean -j1 "$d/Mutant.lean" >"$d/log" 2>&1; then fail "mutation survived $2"; fi
    grep -Eq 'error: (Tactic .decide.|tactic .decide.|type mismatch|application type mismatch|unsolved goals|omega could not prove|tactic .omega.|failed to synthesize|invalid .decide.|declaration has metavariables)' "$d/log" ||
        { cat "$d/log"; fail "unexpected failure $2"; }
    echo "rejected $2"
}
mutate 's/: 2 \* changes x y ≤ square/: 3 * changes x y ≤ square/' 'distance coefficient 3'
mutate 's/≤ ((n\^rs.length)\^10)\^n := by/≤ ((n^rs.length)^9)^n := by/' 'stronger entropy bound'
mutate 's/\[0\] = -1 ∧ grid/[0] = 0 ∧ grid/' 'truncation instead of floor'
echo PASS
