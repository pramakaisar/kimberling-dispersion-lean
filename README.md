# Kimberling's dispersion conjectures for Q ≡ 1 (mod 4): proof and Lean 4 formalization

Author: **Prama Kaisar Suryadana** (independent researcher, South Jakarta, Indonesia)

This repository contains a proof, formalized in Lean 4 with Mathlib, of the conjectures in
Section 6 of

> C. Kimberling, *The equation (j+k+1)² − 4k = Qn² and related dispersions*,
> Journal of Integer Sequences 10 (2007), Article 07.2.7,

for every nonsquare Q ≡ 1 (mod 4): Conjectures 1 and 2 (the two floor-function maps keep `j`,
respectively `k`, fixed) and the conjecture that the fixed-j and fixed-k arrays are dispersions.
The case Q = 13 corresponds to OEIS A120862 and A120863.

One correction to the printed text: the conjectures end by citing recurrence (21),
`n₂ = 2u·n₁ − n`. For Q ≡ 1 (mod 4), with `u² − Qy² = 4`, the correct recurrence is
`n₂ = u·n₁ − n`, and that is what is proved here. The printed form is refuted in
`blind/Compare.lean`.

## Contents

| Path | What it is |
|---|---|
| `paper/kimberling-note.pdf`, `.tex` | The note with the mathematical proof |
| `Full.lean` | The general formalization. Headline theorem: `kimberling_general`. Also `conjecture1_paper`, `conjecture2_paper`, `recurrence`, `dispersion`, `dispersion_K93`, `rows_fixed`, `paper_arrays` |
| `CrossCheck.lean` | Shows that the general theorems at Q = 13, (u, y) = (11, 3) imply the Left to Solve statements for `oeis-a120862` and `oeis-a120863` verbatim |
| `blind/Blind.lean` | An independent formal statement of Section 6, written from Kimberling's paper without sight of `Full.lean` (statements only, `sorry` proofs) |
| `blind/Compare.lean` | Proves every statement of `blind/Blind.lean` from the theorems of `Full.lean`, including Kimberling's 1993 conditions (D1)–(D4) and (I1)–(I4) literally, with no `sorry` |

`blind/Compare.lean` and `CrossCheck.lean` each begin with a copy of the part of `Full.lean`
they depend on, so every file is self-contained and imports only Mathlib.

## Checking it

Toolchain: Lean `v4.33.1` (see `lean-toolchain`), Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474` (see `lakefile.toml`).

```
lake exe cache get
lake env lean Full.lean
lake env lean CrossCheck.lean
lake env lean blind/Compare.lean
```

`Full.lean`, `CrossCheck.lean` and `blind/Compare.lean` contain no `sorry`, no added axioms and
no `native_decide`; `#print axioms` on the main theorems reports only `propext`,
`Classical.choice` and `Quot.sound`.

## Status and credits

- The fixed-j case for Q = 13 was accepted by the Left to Solve project as the solution of
  problem `oeis-a120862` (pull request #144187 of `lefttosolve2/open-math-agents`).
- The fixed-k case for Q = 13 (`oeis-a120863`) was stated and proved in Lean on that site,
  independently and earlier, by another contributor (pull requests #108715 and #108985).
- `CrossCheck.lean` quotes the two statement files of `lefttosolve2/open-math-agents`
  verbatim; that project is licensed under Apache-2.0.
- For Q = 5 the arrays are the Wythoff difference array and the Fraenkel array, treated in
  C. Kimberling, *The equation m² − 4k = 5n² and unique representations of positive integers*,
  Fibonacci Quarterly 45 (2007), 304–312.
- The general theorem has not been peer reviewed.

## Who did what

Prama Kaisar Suryadana initiated, directed and orchestrated the project and set its strategy;
he did not write the proofs. He set the goal of proving the
conjectures for every nonsquare Q ≡ 1 (mod 4) rather than for Q = 13 alone, required a complete
formal proof with no unproved assumptions and no weakening of the statements, and specified the
verification: the comparison with the independently written Left to Solve statements, an
independent re-formalization, and repeated adversarial review of the statement, the proof and
the note. He compared the formal statement with Kimberling's paper, supplied the reference
sources, and reviewed and approved the note.

Within that direction, the proof, the Lean formalization and the text of the note were produced
by the AI system Claude (Anthropic). Independent AI reviewers were asked to break the result:
to compare the formal statement with Kimberling's paper, to look for shortcuts in the Lean
proof, to search for numerical counterexamples, and to referee the written proof. The
corrections they prompted are incorporated. The author takes responsibility for the content.

## License

Apache-2.0 (see `LICENSE`).
