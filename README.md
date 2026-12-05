# Kimberling's dispersion conjectures for Q ≡ 1 (mod 4)

**A proof, checked in Lean 4, of the conjectures in Section 6 of C. Kimberling,
[*The equation (j+k+1)² − 4k = Qn² and related dispersions*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling2/kimberling45.html)
(J. Integer Sequences 10 (2007), Article 07.2.7), for every nonsquare Q ≡ 1 (mod 4).**
The case Q = 13 is OEIS [A120862](https://oeis.org/A120862) and [A120863](https://oeis.org/A120863).

Author: Prama Kaisar Suryadana (independent researcher, South Jakarta, Indonesia)

[![check](https://github.com/pramakaisar/kimberling-dispersion-lean/actions/workflows/check.yml/badge.svg)](https://github.com/pramakaisar/kimberling-dispersion-lean/actions/workflows/check.yml)
Every push is rebuilt and re-checked by GitHub; the badge shows the result.

## What is proved

Every positive integer n has exactly one pair of positive integers (j, k) with
(j+k+1)² − 4k = Qn². Let (u, y) be the least positive solution of u² − Qy² = 4 and

F(n) = ⌊r·n⌋ − ⌊y · frac(ω·n)⌋,  with r = (u + y√Q)/2, ω = (1 + √Q)/2.

1. **Conjecture 1.** n and F(n) have the same j.
2. **Conjecture 2.** n and G(n) = F(n) + y have the same k.
3. **Dispersions.** Start row 1 at 1, start each new row at the smallest unused positive integer,
   and keep applying F (or G) along a row. Every positive integer then appears exactly once, and
   the array is a dispersion.

For Q = 13, (u, y) = (11, 3), the map F gives A120862:

```
1, 10, 109, 1189, ...   (j = 1)
2, 20, 218, 2378, ...   (j = 4)
3, 30, 327, 3567, ...   (j = 9)
4, 43, 469, 5116, ...   (j = 3)
```

**One correction to the paper.** Both conjectures end with recurrence (21), printed as
n₂ = 2u·n₁ − n. That formula belongs to the Q ≡ 0 (mod 4) case. For Q ≡ 1 (mod 4) the
coefficient is u: here 109 = 11·10 − 1. The OEIS entries already use 11. The corrected
recurrence is proved.

**Why it is true.** With s(n) the largest integer of the parity of n with s² < Qn², the floor
formula collapses to F(n) = (u·n + y·s(n))/2. That is multiplication of (s(n) + n√Q)/2 by the
unit (u + y√Q)/2 of norm 1. The product is (s(F(n)) + F(n)√Q)/2, so its norm, which is −j, is
unchanged. For G the same works with s + 2 in place of s, and the norm is k. The full argument is in
[the note](paper/kimberling-note.pdf) (6 pages).

## Check it

The whole result is one theorem, `kimberling_general`, in
[`Full.lean`, lines 1336–1388](Full.lean#L1336-L1388). With
[elan](https://lean-lang.org/install) installed:

```
git clone https://github.com/pramakaisar/kimberling-dispersion-lean
cd kimberling-dispersion-lean
lake exe cache get      # prebuilt Mathlib, a few minutes, about 7 GB
./check.sh              # about a minute; ends with: ALL CHECKS PASSED
```

`check.sh` compiles everything, confirms there is no `sorry`, no added axiom and no
`native_decide`, and prints the axioms each main theorem depends on:

```
'KimberlingDispersion.kimberling_general' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These three are Lean's standard axioms.

The case Q = 13, exactly as Lean states it ([`kimberling_Q13`](Full.lean#L1436-L1444); `0` and
`3` select F and G, and the last two lines are the first terms of A120862 and A120863):

```lean
theorem kimberling_Q13 :
    leastU 13 = 11 ∧ leastY 13 = 3 ∧
    IsDispersion (entry 13 11 3 0) ∧ IsDispersion (entry 13 11 3 3) ∧
    (∀ g h : ℕ, entry 13 11 3 0 g (h + 2) = 11 * entry 13 11 3 0 g (h + 1) - entry 13 11 3 0 g h) ∧
    (∀ g h : ℕ, entry 13 11 3 3 g (h + 2) = 11 * entry 13 11 3 3 g (h + 1) - entry 13 11 3 3 g h) ∧
    (∀ n : ℕ, 0 < n → step 13 11 3 0 (step 13 11 3 0 n) + n = 11 * step 13 11 3 0 n ∧
      step 13 11 3 3 (step 13 11 3 3 n) + n = 11 * step 13 11 3 3 n) ∧
    (entry 13 11 3 0 0 0 = 1 ∧ entry 13 11 3 0 0 1 = 10 ∧ entry 13 11 3 0 0 2 = 109) ∧
    (entry 13 11 3 3 0 0 = 1 ∧ entry 13 11 3 3 0 1 = 13 ∧ entry 13 11 3 3 0 2 = 142)
```

**Reviewing it properly** takes about 20 minutes and is laid out in [REVIEW.md](REVIEW.md):

1. Does the Lean statement say what the paper says? (130 lines to read, mapped to Section 6.)
2. Is there any cheating?
3. Run it yourself.
4. Cross-checks against statements written by others.

## Files

| Path | What it is |
|---|---|
| [`paper/kimberling-note.pdf`](paper/kimberling-note.pdf) | The written proof |
| [`Full.lean`](Full.lean) | The formal proof |
| [`REVIEW.md`](REVIEW.md) | How to review it, step by step |
| `check.sh`, `Axioms.lean`, `.github/workflows/check.yml` | The automatic checks, also run by GitHub on every push |
| `CrossCheck.lean`, `blind/` | Cross-checks (see REVIEW.md, step 4) |
| `examples/arrays.py` | Rebuilds the Q = 13 arrays and compares them with the OEIS |

## Status

- The fixed-j case for Q = 13 was accepted by the Left to Solve project as the solution of
  `oeis-a120862`
  ([pull request #144187](https://github.com/lefttosolve2/open-math-agents/pull/144187)).
- The fixed-k case for Q = 13 was stated and proved in Lean earlier by another contributor to
  that project (statement
  [#108715](https://github.com/lefttosolve2/open-math-agents/pull/108715), proof
  [#108985](https://github.com/lefttosolve2/open-math-agents/pull/108985)). The general theorem
  here covers both cases and all other Q.
- For Q = 5 the arrays are the Wythoff difference array and the Fraenkel array (C. Kimberling,
  Fibonacci Quarterly 45 (2007), 304–312).
- Not yet peer reviewed.

## Who did what

Prama Kaisar Suryadana initiated, directed and orchestrated the project and set its strategy:
the goal of proving the conjectures for every nonsquare Q ≡ 1 (mod 4) rather than for Q = 13
alone, the requirement of a complete formal proof with no unproved assumptions and no weakened
statements, and the verification plan (comparison with the Left to Solve statements, a second
formulation written without sight of the first, and repeated adversarial review). He compared the
formal statement with Kimberling's paper, supplied the reference sources, and reviewed and
approved the note. He did not write the
proofs: the proof, the Lean formalization, the text of the note and the adversarial reviews were
produced by the AI system Claude (Anthropic) within that direction. The author takes
responsibility for the content.

License: Apache-2.0. `CrossCheck.lean` quotes two statement files from
`lefttosolve2/open-math-agents` (Apache-2.0).
