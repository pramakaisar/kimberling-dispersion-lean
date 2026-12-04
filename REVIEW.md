# How to review this proof

Four steps, in order. Step 1 needs no software.

## Step 1. Does the Lean statement say what the paper says?

Open [`Full.lean`](Full.lean) beside Section 6 of
[Kimberling's paper](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling2/kimberling45.html).
Only about 130 lines decide what is claimed: the definitions below and one theorem statement.

**Definitions**

| Lines | Name | Meaning |
|---|---|---|
| [51–57](Full.lean#L51-L57) | `step Q u y c n` | ⌊r·n⌋ − ⌊y·frac(ω·n)⌋ + c. `c = 0` is F, `c = y` is G. |
| [59–66](Full.lean#L59-L66) | `row` | First term, its `step`, then xₕ = u·xₕ₋₁ − xₕ₋₂. |
| [68–75](Full.lean#L68-L75) | `seed g` | First term of row g: the least positive integer not in an earlier row. |
| [77–80](Full.lean#L77-L80) | `entry Q u y c g h` | The array: row g, column h, both counted from 0. |
| [82–94](Full.lean#L82-L94) | `IsDispersion` | Positive entries; first column increasing; rows increasing; every positive integer exactly once; the interspersion property. |
| [913–921](Full.lean#L913-L921) | `leastU`, `leastY` | The paper's (u, y). |
| [941–956](Full.lean#L941-L956) | `paperJ`, `paperK` | The printed formulas (5), (6) for j and k (with Q₁ = √Q/2). |
| [1167–1183](Full.lean#L1167-L1183) | `SameJ`, `SameK`, `PaperStart` | Kimberling's choice of first terms: n starts a row when it is not on the sequence generated from a smaller first term of its own class (same j, or same k). |

**The theorem** `kimberling_general` is a conjunction of seven items.

| Item | Lines | In the paper | What it says |
|---|---|---|---|
| 0 | [1338–1340](Full.lean#L1338-L1340) | "least positive x with x² − 4 = Qy²" | (u, y) is a positive solution and u is least. |
| 1 | [1341–1346](Full.lean#L1341-L1346) | Theorem 2 | (j, k) is unique and given by formulas (5), (6). |
| 2 | [1347–1355](Full.lean#L1347-L1355) | Conjecture 1 | If (j+k−1)² + 4j = Qn², then n₁ = F(n) is positive, k₁ from formula (6) is a positive integer, (j+k₁−1)² + 4j = Qn₁², and F(n₁) = u·n₁ − n. |
| 3 | [1356–1364](Full.lean#L1356-L1364) | Conjecture 2 | The same for G, with (j+k+1)² − 4k = Qn² and j₁ from formula (5). |
| 4 | [1365–1366](Full.lean#L1365-L1366) | "we conjecture that they are dispersions" | Both arrays satisfy `IsDispersion`. |
| 5 | [1367–1371](Full.lean#L1367-L1371) | "fixed-j", "fixed-k" | Each row has a single j (resp. k). Two rows may share one: for Q = 13, the rows starting at 3 and at 5 both have j = 9. |
| 6 | [1372–1388](Full.lean#L1372-L1388) | construction of Sections 4–6 | `step` equals the printed floor expression; the first terms are exactly Kimberling's (`PaperStart`) and exactly the positive integers that are not values of the map. |

**Differences in form from the paper**

| Lean | Paper | Why it is the same claim |
|---|---|---|
| Recurrence coefficient `u` | (21) prints 2u | (21) is from Section 4 (Q ≡ 0 mod 4), where the unit has trace 2u; in Section 6 the trace is u. The paper's own examples (1, 10, 109) use 11, and so does the OEIS. `blind/Compare.lean` proves the printed form false (at Q = 5). |
| Rows and columns from 0 | from 1 | `entry g h` is the paper's entry (g+1, h+1). |
| Array built by "least unused integer" | built class by class, then rows sorted | Item 6 proves the first terms coincide. OEIS A120862 uses the "least unused" form. |
| `IsDispersion`: five conditions | "dispersion of a sequence" (Section 3); (D1)–(D4), (I1)–(I4) in Kimberling 1993 | Item 6 gives "first column = complement of the map's values"; [`dispersion_K93`](Full.lean#L1513-L1519) gives "each entry is `step` of the previous one"; `blind/Compare.lean` proves (D1)–(D4) and (I1)–(I4) as stated in Kimberling (1993). |
| `.toNat`, subtraction in ℕ, `sInf` (each has a default value 0) | integers | Item 6 states `step` as an integer equation; items 0 and 4 give positive, increasing values, so no default is ever used. |

**Notation**

| Lean | Meaning |
|---|---|
| `(n : ℝ)` | n regarded as a real number |
| `⌊x⌋`, `Int.fract x` | floor, fractional part |
| `∃! x, P x` | exactly one x satisfies P |
| `jk.1`, `jk.2` | the components of a pair |
| `StrictMono f` | f is strictly increasing |
| `∀ u y, u = leastU Q → y = leastY Q → …` | "let (u, y) be the least solution; then …" |

## Step 2. Is there any cheating?

| Possible trick | What rules it out |
|---|---|
| A gap (`sorry`) or an added axiom | `Axioms.lean` prints the axioms behind the main theorems: only `propext`, `Classical.choice`, `Quot.sound`, Lean's standard three. A gap would show as `sorryAx`. |
| `native_decide`, `unsafe`, custom notation, macros, attributes, redefined instances | `check.sh` searches the proof files for 35 such keywords and for any attribute. None occur. |
| Hidden code in imports | Every proof file imports Mathlib only; `Axioms.lean` imports `Full` only. |
| Definitions that make the theorem empty | The 130 lines of Step 1. Also [`kimberling_Q13`](Full.lean#L1436-L1444): for Q = 13, (u, y) = (11, 3) and the arrays begin 1, 10, 109 and 1, 13, 142. |
| A theorem about a different array than the paper's | Item 6, and Step 4. |
| Altered copies of `Full.lean` inside the cross-check files | `check.sh` compares them byte for byte. |
| Declarations slipped past the kernel | `check.sh` re-checks every declaration of `Full` and `CrossCheck` with Lean's kernel, from the compiled files (`leanchecker`). |

Whether the Lean statement matches Kimberling's English is the one thing no program can check;
that is Step 1.

## Step 3. Run it yourself

Needs [elan](https://lean-lang.org/install), about 7 GB of disk and 8 GB of RAM. Lean `v4.33.1`
and the Mathlib revision are pinned in `lean-toolchain` and `lakefile.toml`; do not run
`lake update`.

```
git clone https://github.com/pramakaisar/kimberling-dispersion-lean
cd kimberling-dispersion-lean
lake exe cache get      # prebuilt Mathlib, a few minutes
./check.sh              # about a minute; ends with: ALL CHECKS PASSED
```

`check.sh` runs six checks: imports; forbidden keywords; embedded copies; build of `Full`,
`CrossCheck` and `blind/Compare.lean` with no warnings; axioms (35 printed lines, all standard);
kernel replay.

By hand:

```
lake build                           # ends with: Build completed successfully
lake env lean blind/Compare.lean     # 14 axiom lines
lake env lean Axioms.lean            # 13 axiom lines
python3 examples/arrays.py           # exact-integer comparison with the OEIS; prints OK
```

## Step 4. Cross-checks

**Statements written by others (`CrossCheck.lean`).** The Left to Solve project holds Lean
statements of the two Q = 13 problems, written by other contributors:
[`oeis-a120862`](https://github.com/lefttosolve2/open-math-agents/blob/9bd07bc90f/statements/oeis-a120862.lean),
[`oeis-a120863`](https://github.com/lefttosolve2/open-math-agents/blob/a56fdae932/statements/oeis-a120863.lean).
`CrossCheck.lean` quotes both unchanged and proves them from the general theorems at Q = 13,
(u, y) = (11, 3). The definitions in `Full.lean` generalize those of the `oeis-a120862`
statement (13, 11, 3 become Q, u, y); the `oeis-a120863` statement is formulated differently
(rows from 1, a different statement of interspersion).

**A second formulation (`blind/`).** `blind/Blind.lean` restates Section 6 with different
modelling choices: integer-valued maps, first terms chosen class by class, rows as repeated
application of the map, and Kimberling's 1993 conditions (D1)–(D4), (I1)–(I4). It was written in
a separate session that was not shown `Full.lean`, and it contains statements only (12 `sorry`s
on purpose). `blind/Compare.lean` settles all 12 from `Full.lean`: 10 are proved, and the 2 that
use the printed coefficient 2u are proved false.
