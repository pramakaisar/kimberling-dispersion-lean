#!/usr/bin/env bash
# Reviewer check. From a fresh clone:  lake exe cache get && ./check.sh
# Prints "ALL CHECKS PASSED" and exits 0 on success.
set -euo pipefail
cd "$(dirname "$0")"
PROOFS="Full.lean CrossCheck.lean blind/Compare.lean"
STD='depends on axioms: [propext, Classical.choice, Quot.sound]'
fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== 1/6 imports: every file imports Mathlib only (Axioms.lean imports Full only)"
for f in $PROOFS blind/Blind.lean; do
  [ "$(grep -E '^\s*import' "$f")" = "import Mathlib" ] || fail "$f: unexpected imports"
done
[ "$(grep -E '^\s*import' Axioms.lean)" = "import Full" ] || fail "Axioms.lean: unexpected imports"

echo "== 2/6 forbidden words in the proof files (expect no hits)"
BAD='sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|instance|set_option|attribute|elab|run_cmd|run_meta|initialize|partial|csimp|reduceBool|ofReduceBool|decide|local|scoped|private|unseal|#eval|#exit'
if grep -nwE "$BAD" $PROOFS; then fail "forbidden word found"; fi
if grep -n '@\[' $PROOFS; then fail "attribute found"; fi

echo "== 3/6 the copies of Full.lean and Blind.lean inside the other files are exact"
N1=$(grep -n '^end KimberlingDispersion$' Full.lean | sed -n 1p | cut -d: -f1)   # end of Part I
N2=$(grep -n '^end KimberlingDispersion$' Full.lean | sed -n 2p | cut -d: -f1)   # end of Part II
cmp <(head -n "$N1" Full.lean) <(head -n "$N1" CrossCheck.lean)     || fail "CrossCheck prefix differs from Full.lean"
cmp <(head -n "$N2" Full.lean) <(head -n "$N2" blind/Compare.lean)  || fail "Compare prefix differs from Full.lean"
blind_part() { awk '/^namespace Blind$/{p=1} /^\/-! ## The statements as theorems/||/^end Blind$/{p=0} p' "$1"; }
[ "$(blind_part blind/Blind.lean | wc -l)" -gt 100 ] || fail "Blind.lean: statements not found"
cmp <(blind_part blind/Blind.lean) <(blind_part blind/Compare.lean) || fail "Compare Part B differs from Blind.lean"

echo "== 4/6 build Full and CrossCheck, compile blind/Compare.lean (no warnings, no errors)"
LOG=$(mktemp)
lake build Full CrossCheck 2>&1 | tee "$LOG"
lake env lean blind/Compare.lean 2>&1 | tee -a "$LOG"
if grep -nE 'warning|error|sorry' "$LOG"; then fail "warnings or errors in build"; fi

echo "== 5/6 axioms"
AX=$(mktemp)
lake env lean Axioms.lean 2>&1 | tee "$AX"
printf 'import CrossCheck\n#print axioms OMA.S_oeis_a120862.main\n#print axioms OMA.S_oeis_a120863.main\n' \
  | lake env lean --stdin 2>&1 | tee -a "$AX"
grep 'depends on axioms' "$LOG" >> "$AX" || true
[ "$(grep -c 'KimberlingDispersion.kimberling_general' "$AX")" -ge 1 ] || fail "headline theorem not printed"
if grep -vF "$STD" "$AX"; then fail "non-standard axiom or unexpected output"; fi
echo "$(grep -cF "$STD" "$AX") axiom lines checked, all on [propext, Classical.choice, Quot.sound]"

echo "== 6/6 kernel replay of the compiled modules (leanchecker)"
lake env leanchecker Full CrossCheck || fail "leanchecker"

echo "ALL CHECKS PASSED"
