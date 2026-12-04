import Mathlib

/-!
# Kimberling's dispersion conjectures for `Q ≡ 1 (mod 4)`

Source: C. Kimberling, "The Equation (j+k+1)^2 - 4k = Q n^2 and Related Dispersions",
Journal of Integer Sequences 10 (2007), Article 07.2.7, Section 6: Conjectures 1 and 2 and the
conjecture that the fixed-j and fixed-k arrays are dispersions. OEIS A120862 and A120863 are the
case `Q = 13`. The written proof followed here is `paper/kimberling-note.tex` ("the note").

Setting: `Q ≡ 1 (mod 4)`, and `u, y` positive integers with `u^2 - 4 = Q y^2`. Every theorem
allows any such pair, except `kimberling_general` and `kimberling_Q13`, which take the paper's
pair (least `u`). Put `r = (u + y √Q)/2`, `ω = (1 + √Q)/2`.

* fixed-j step (Conjecture 1): `n ↦ ⌊r n⌋ - ⌊y · fract(ω n)⌋`
* fixed-k step (Conjecture 2): `n ↦ ⌊r n⌋ - ⌊y · fract(ω n)⌋ + y`

Recurrence (21) is printed as `n₂ = 2u n₁ - n`, its form for `Q ≡ 0 (mod 4)`. For
`Q ≡ 1 (mod 4)` the coefficient is `u` (`11` for `Q = 13`, as in the OEIS entries and in the
paper's examples), and that is what is proved here.

## How to read this file

**What is claimed.** Read the definitions `step`, `row`, `seed`, `entry`, `IsDispersion` (just
below), then `leastU`/`leastY`, `Q₁`, `paperJ`/`paperK`, `SameJ`/`SameK`/`PaperStart`, then the
statements of `kimberling_general` and `dispersion_K93`. Everything else is proof.

**Structure.**
* Part I, helper development (any solution `(u, y)`): `Hyp`; `s` with `Hyp.s_spec`,
  `Hyp.s_unique`; `F` with `two_F`, `F_pos`; `s_F`, `D_F`, `F_F`; `F_gap`; `step_eq`; `Good` and
  `Good.isDispersion`; `jlem`, `repr_s`.
* Part I, main results: `repr_unique`, `conjecture1`, `conjecture2`, `recurrence`, `dispersion`,
  `rows_fixed`.
* Part II (the paper's own form): `exists_pell`, `leastU_spec`; `paper_eq`, `theorem2`;
  `step_floor`; `conjecture1_paper`, `conjecture2_paper`; `paper_arrays`; `kimberling_general`;
  `kimberling_Q13`. Last section: `dispersion_K93`.

**Correspondence with the note.**
* Lemma 4 (representation via `s(n)`): `jlem`, `repr_s`, `repr_unique`.
  Remark 5 (closed formulas): `paper_eq`, `paper_repr`, `theorem2`.
* Lemma 6 (`F(n) = (u n + y s(n))/2`): `two_F`, `step_eq`. Lemma 7 (monotonicity): `F_pos`,
  `s_succ`, `F_gap`, `Good.mono`.
* Theorem 1 (a), (b): `s_F`, `D_F`, then `conjecture1`, `conjecture2` and their `_paper` forms;
  (c) and Remark 3: `F_F`, `recurrence`.
* Theorem 2 (i): `Good.isDispersion`, `dispersion`, `dispersion_K93`; (ii): `D_iter`,
  `rows_fixed`; (iii): `Good.seed_range`, `Good.start_iff`, `paper_arrays`.
-/

namespace KimberlingDispersion

/-- The map `n ↦ n₁` of Conjectures 1 and 2: `⌊r n⌋ - ⌊y · fract(ω n)⌋ + c`, where
`r = (u + y √Q)/2` and `ω = (1 + √Q)/2`. `c = 0` is the fixed-j map (the note's `F`), `c = y`
the fixed-k map (the note's `G`). Under `Hyp` the floor difference is nonnegative (`step_int`),
so `toNat` is the identity on it. -/
noncomputable def step (Q u y c n : ℕ) : ℕ :=
  (⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
    ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋).toNat + c

/-- The row with first term `seed`: second term `step seed`, then `x_h = u x_{h-1} - x_{h-2}`
(recurrence (21) with coefficient `u`). For a `Good` map and a positive first term the
subtraction is exact: the row is the sequence of `step`-iterates of its first term
(`Good.row_eq`). -/
noncomputable def row (Q u y c seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | 1 => step Q u y c seed
  | h + 2 => u * row Q u y c seed (h + 1) - row Q u y c seed h

/-- First term of row `g` (rows counted from 0): the least positive integer not in rows
`0, …, g-1`. For a `Good` map such an integer exists (`Good.U_nonempty`), so the `sInf` is a
minimum (`Good.seed_mem`). -/
noncomputable def seed (Q u y c : ℕ) (g : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ r : ℕ, r < g → ∀ h : ℕ, row Q u y c (seed Q u y c r) h ≠ n}
termination_by g
decreasing_by omega

/-- The array. `entry Q u y c g h` is the term in row `g`, column `h`, both counted from 0: the
paper's entry in row `g+1`, column `h+1`. `c = 0` gives the fixed-j array, `c = y` the fixed-k
array. -/
noncomputable def entry (Q u y c g h : ℕ) : ℕ := row Q u y c (seed Q u y c g) h

/-- The interspersion property of Kimberling (1993), indices from 0: entries positive; first
column strictly increasing; each row strictly increasing; every positive integer occurs exactly
once; and any two rows interlace: `D g i < D r h < D g (i+1)` implies
`D g (i+1) < D r (h+1) < D g (i+2)`. That every column increases, and that the array is the
dispersion of the sequence `step` (conditions (D1)–(D4) of Kimberling (1993)), is in
`paper_arrays` and `dispersion_K93`. -/
def IsDispersion (D : ℕ → ℕ → ℕ) : Prop :=
  (∀ g h : ℕ, 0 < D g h) ∧
  StrictMono (fun g => D g 0) ∧
  (∀ g : ℕ, StrictMono (D g)) ∧
  (∀ n : ℕ, 0 < n → ∃! gh : ℕ × ℕ, D gh.1 gh.2 = n) ∧
  (∀ g r i h : ℕ, D g i < D r h → D r h < D g (i + 1) →
    D g (i + 1) < D r (h + 1) ∧ D r (h + 1) < D g (i + 2))

/-! ## Part I, helper development

Throughout, `(u, y)` is any positive solution of `u² = Q y² + 4` with `Q ≡ 1 (mod 4)`. -/

section Helpers

variable {Q u y : ℕ}

/-! ### Arithmetic consequences of the hypotheses

`u ≡ y (mod 2)`, `u ≥ y + 2`, and `Q n²` is not a square for `n ≥ 1`. -/

/-- The standing hypotheses: `Q ≡ 1 (mod 4)`, `y > 0`, `u² = Q y² + 4`. -/
structure Hyp (Q u y : ℕ) : Prop where
  hQ : Q % 4 = 1
  hy : 0 < y
  hu : u ^ 2 = Q * y ^ 2 + 4

/-- `u ≡ y (mod 2)`, because `Q` is odd. -/
lemma Hyp.par (H : Hyp Q u y) : (u + y) % 2 = 0 := by
  have hQo : ¬ Even Q := by rw [Nat.even_iff]; have := H.hQ; omega
  have h4 : Even 4 := ⟨2, rfl⟩
  have h : Even (u ^ 2) ↔ Even (Q * y ^ 2 + 4) := by rw [H.hu]
  rw [Nat.even_pow' two_ne_zero, Nat.even_add, Nat.even_mul, Nat.even_pow' two_ne_zero] at h
  have h' : Even u ↔ Even y := by tauto
  simp only [Nat.even_iff] at h'
  omega

lemma Hyp.hu' (H : Hyp Q u y) : u * u = Q * (y * y) + 4 := by
  have := H.hu
  nlinarith [this]

lemma Hyp.Qpos (H : Hyp Q u y) : 0 < Q := by
  have := H.hQ
  omega

/-- `u ≥ y + 2`; in particular `u ≥ 3`. -/
lemma Hyp.lt (H : Hyp Q u y) : y + 2 ≤ u := by
  have h1 := H.par
  have h2 := H.hu'
  have hQp := H.Qpos
  by_contra hcon
  have h3 : u ≤ y := by omega
  have h4 := Nat.mul_le_mul h3 h3
  have h5 : y * y ≤ Q * (y * y) := Nat.le_mul_of_pos_left _ hQp
  omega

/-- The same facts in the form used in parity arguments: `u = y + 2a` with `a ≥ 1`, and
`Q = 4b + 1`. -/
lemma Hyp.dec (H : Hyp Q u y) : ∃ a b, u = y + 2 * a ∧ 1 ≤ a ∧ Q = 4 * b + 1 := by
  have h1 := H.par
  have h2 := H.lt
  have h3 := H.hQ
  exact ⟨(u - y) / 2, Q / 4, by omega, by omega, by omega⟩

/-- For `n ≥ 1`, `Q n²` is not a perfect square. -/
lemma Hyp.not_sq (H : Hyp Q u y) {n r : ℕ} (hn : 0 < n) : r * r ≠ Q * n * n := by
  intro h
  have hd : n ∣ r := by
    have h2 : n ^ 2 ∣ r ^ 2 := ⟨Q, by nlinarith [h]⟩
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp h2
  obtain ⟨q, rfl⟩ := hd
  have hq : Q = q * q := by
    have h3 : n * n * Q = n * n * (q * q) := by nlinarith [h]
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hn) h3
  have hu' := H.hu'
  have hy := H.hy
  have hQp := H.Qpos
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hq
      omega
    · exact h0
  obtain ⟨w, hw⟩ : ∃ w, w = q * y := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hw]; exact Nat.mul_pos hq1 hy
  have hu2 : u * u = w * w + 4 := by rw [hu', hq, hw]; ring
  rcases Nat.lt_or_ge u (w + 1) with h1 | h1
  · have h2 : u ≤ w := by omega
    have := Nat.mul_le_mul h2 h2
    omega
  · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · rw [← h2] at hu2
      ring_nf at hu2
      omega
    · have h3 : w + 2 ≤ u := h2
      have := Nat.mul_le_mul h3 h3
      nlinarith

/-! ### The number `s(n)`

`s(n)` is the integer with `s ≡ n (mod 2)` and `s < √Q n < s + 2`. The representation of `n` is
`j = (Q n² - s²)/4`, `k = ((s + 2)² - Q n²)/4` (note, Lemma 4), so everything below is phrased
through `s`. -/

/-- The note's `s(n)`: for `n ≥ 1`, the largest integer `s ≡ n (mod 2)` with `s² < Q n²`,
computed from the integer square root of `Q n²`. -/
def s (Q n : ℕ) : ℕ :=
  if (Nat.sqrt (Q * n * n) + n) % 2 = 0 then Nat.sqrt (Q * n * n)
  else Nat.sqrt (Q * n * n) - 1

/-- Characterization of `s = s(n)`: `s ≡ n (mod 2)` and `s² < Q n² < (s + 2)²`. -/
lemma Hyp.s_spec (H : Hyp Q u y) {n : ℕ} (hn : 0 < n) :
    (s Q n + n) % 2 = 0 ∧ s Q n * s Q n < Q * n * n ∧
      Q * n * n < (s Q n + 2) * (s Q n + 2) := by
  have h1 := Nat.sqrt_le (Q * n * n)
  have h2 := Nat.lt_succ_sqrt (Q * n * n)
  have h3 := H.not_sq (r := Nat.sqrt (Q * n * n)) hn
  have hN : 0 < Q * n * n := Nat.mul_pos (Nat.mul_pos H.Qpos hn) hn
  unfold s
  generalize Nat.sqrt (Q * n * n) = r at *
  generalize Q * n * n = N at *
  have h4 : r * r < N := lt_of_le_of_ne h1 h3
  split_ifs with h
  · refine ⟨h, h4, ?_⟩
    simp only [Nat.succ_eq_add_one] at h2
    nlinarith
  · rcases r with _ | t
    · simp at h2
      omega
    · simp only [Nat.succ_eq_add_one] at h2
      refine ⟨by omega, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        nlinarith
      · simp only [Nat.add_sub_cancel]
        exact h2

/-- These properties determine `s(n)`. This is how `s` is evaluated at a new argument
(`s_F`, `repr_s`). -/
lemma Hyp.s_unique (H : Hyp Q u y) {n t : ℕ} (hn : 0 < n) (hp : (t + n) % 2 = 0)
    (h1 : t * t < Q * n * n) (h2 : Q * n * n < (t + 2) * (t + 2)) : s Q n = t := by
  obtain ⟨p, a, b⟩ := H.s_spec hn
  rcases lt_trichotomy (s Q n) t with h | h | h
  · have h3 : s Q n + 2 ≤ t := by omega
    have := Nat.mul_le_mul h3 h3
    omega
  · exact h
  · have h3 : t + 2 ≤ s Q n := by omega
    have := Nat.mul_le_mul h3 h3
    omega

lemma s_zero (Q : ℕ) : s Q 0 = 0 := by
  simp [s]

/-! ### The integer form `F` of the step map

`F` is defined by integer arithmetic only; `step_eq` below shows it equals the floor expression.
All later arguments use `F`. -/

/-- `F(n) = (u n + y (s(n) + e))/2` (note, Lemma 6). `e = 0` is the fixed-j map `F`; `e = 2` is
the fixed-k map `G = F + y`. -/
def F (Q u y e n : ℕ) : ℕ := (u * n + y * s Q n + y * e) / 2

/-- The division by 2 in `F` is exact: `2 F(n) = u n + y s(n) + y e` for `n ≥ 1` and
`e ∈ {0, 2}`. -/
lemma two_F (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) :
    2 * F Q u y e n = u * n + y * s Q n + y * e := by
  obtain ⟨hp, -, -⟩ := H.s_spec hn
  obtain ⟨a, b, ha, -, -⟩ := H.dec
  obtain ⟨k, hk⟩ : ∃ k, s Q n + n = 2 * k := ⟨(s Q n + n) / 2, by omega⟩
  have hun : u * n = y * n + 2 * (a * n) := by rw [ha]; ring
  have hyk : y * s Q n + y * n = 2 * (y * k) := by rw [← mul_add, hk]; ring
  unfold F
  rcases he with rfl | rfl <;> omega

lemma F_zero {e : ℕ} (he : e = 0 ∨ e = 2) : 2 * F Q u y e 0 = y * e := by
  unfold F
  rw [s_zero]
  rcases he with rfl | rfl <;> omega

/-- `F(n) > n` for `n ≥ 1` (note, Lemma 7). -/
lemma F_pos (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) : n < F Q u y e n := by
  have h1 := two_F H he hn
  have h2 := H.lt
  have h3 := Nat.mul_le_mul_right n (show 3 ≤ u by have := H.hy; omega)
  omega

/-- All iterates of `F` at a positive integer are positive. -/
lemma F_iter_pos (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) (h : ℕ) :
    0 < (F Q u y e)^[h] n := by
  induction h with
  | zero => simpa using hn
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact lt_trans ih (F_pos H he ih)

/-! ### `F` is multiplication by the unit `ε = (u + y √Q)/2`

`ε · (s(n) + e + n √Q)/2 = (s(F(n)) + e + F(n) √Q)/2` (`s_F`, `two_F`). Hence
`Q n² - (s(n) + e)²`, which is -4 times the norm, is invariant (`D_F`; it is `4j` for `e = 0`
and `-4k` for `e = 2`), and
`ε² = u ε - 1` gives the recurrence (`F_F`). This is the proof of Theorem 1 of the note. -/

/-- Norm identity for multiplication by the unit (the note's (4)): if `2F = U N + Y T` and
`2T₁ = U T + Q Y N`, then `Q F² - T₁² = Q N² - T²`. -/
lemma int_key (Q U Y N T F T1 : ℤ) (hU : U ^ 2 = Q * Y ^ 2 + 4) (hF : 2 * F = U * N + Y * T)
    (ht : 2 * T1 = U * T + Q * Y * N) : Q * F ^ 2 - T1 ^ 2 = Q * N ^ 2 - T ^ 2 := by
  have : 4 * (Q * F ^ 2 - T1 ^ 2) = 4 * (Q * N ^ 2 - T ^ 2) := by
    linear_combination (Q * (2 * F + (U * N + Y * T))) * hF
      - (2 * T1 + (U * T + Q * Y * N)) * ht + (Q * N ^ 2 - T ^ 2) * hU
  linarith

/-- If `S² < Q N² < (S+2)²`, `(t + E, F)` is the image of `(S + E, N)` under the unit, and
`S ≤ t`, then `t² < Q F² < (t+2)²`. With `Hyp.s_unique` this identifies `t` as `s(F)`. -/
lemma int_core (Q U Y N S E F t : ℤ) (hU : U ^ 2 = Q * Y ^ 2 + 4) (hE : E = 0 ∨ E = 2)
    (hF : 2 * F = U * N + Y * (S + E)) (ht : 2 * (t + E) = U * (S + E) + Q * Y * N)
    (h1 : S * S < Q * N * N) (h2 : Q * N * N < (S + 2) * (S + 2)) (hge : S ≤ t) :
    t * t < Q * F * F ∧ Q * F * F < (t + 2) * (t + 2) := by
  have key := int_key Q U Y N (S + E) F (t + E) hU hF ht
  rcases hE with rfl | rfl
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- `2 (s(F(n)) + e) = u (s(n) + e) + Q y n`: the first coordinate of `ε · (s(n) + e, n)`. -/
lemma s_F (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) :
    2 * (s Q (F Q u y e n) + e) = u * (s Q n + e) + Q * y * n := by
  obtain ⟨hp, h1, h2⟩ := H.s_spec hn
  obtain ⟨a, b, ha, ha1, hb⟩ := H.dec
  have hlt := H.lt
  obtain ⟨k, hk⟩ : ∃ k, s Q n + e + n = 2 * k :=
    ⟨(s Q n + e + n) / 2, by rcases he with rfl | rfl <;> omega⟩
  have hF := two_F H he hn
  have hF0 : 0 < F Q u y e n := lt_trans hn (F_pos H he hn)
  have huT : u * (s Q n + e) = y * (s Q n + e) + 2 * (a * (s Q n + e)) := by rw [ha]; ring
  have hun : u * n = y * n + 2 * (a * n) := by rw [ha]; ring
  have hQyn : Q * y * n = 4 * (b * y * n) + y * n := by rw [hb]; ring
  have hyk : y * (s Q n + e) + y * n = 2 * (y * k) := by rw [← mul_add, hk]; ring
  have hak : a * (s Q n + e) + a * n = 2 * (a * k) := by rw [← mul_add, hk]; ring
  obtain ⟨t1, ht1⟩ : ∃ t1, 2 * t1 = u * (s Q n + e) + Q * y * n :=
    ⟨y * k + a * (s Q n + e) + 2 * (b * y * n), by linarith [huT, hQyn, hyk]⟩
  obtain ⟨X, hX⟩ : ∃ X, t1 + F Q u y e n = 2 * X :=
    ⟨(y + a) * k + b * y * n, by linarith [huT, hun, hQyn, hyk, hak, ht1, hF]⟩
  have hge : s Q n + e ≤ t1 := by
    have := Nat.mul_le_mul_right (s Q n + e) (show 2 ≤ u by omega)
    omega
  obtain ⟨t, rfl⟩ : ∃ t, t1 = t + e := ⟨t1 - e, by omega⟩
  have hez : (e : ℤ) = 0 ∨ (e : ℤ) = 2 := by rcases he with rfl | rfl <;> simp
  have hUz : (u : ℤ) ^ 2 = Q * y ^ 2 + 4 := by exact_mod_cast H.hu
  have hFz : 2 * (F Q u y e n : ℤ) = u * n + y * (s Q n + e) := by
    have : 2 * F Q u y e n = u * n + y * (s Q n + e) := by rw [hF]; ring
    exact_mod_cast this
  have htz : 2 * ((t : ℤ) + e) = u * (s Q n + e) + Q * y * n := by exact_mod_cast ht1
  have h1z : (s Q n : ℤ) * s Q n < Q * n * n := by exact_mod_cast h1
  have h2z : (Q : ℤ) * n * n < (s Q n + 2) * (s Q n + 2) := by exact_mod_cast h2
  have hgez : (s Q n : ℤ) ≤ t := by
    have : s Q n ≤ t := by omega
    exact_mod_cast this
  obtain ⟨lo, hi⟩ := int_core Q u y n (s Q n) e (F Q u y e n) t hUz hez hFz htz h1z h2z hgez
  have e' : s Q (F Q u y e n) = t := by
    apply H.s_unique hF0 (by omega)
    · exact_mod_cast lo
    · exact_mod_cast hi
  rw [e']
  exact ht1

/-- `Q F(n)² - (s(F(n)) + e)² = Q n² - (s(n) + e)²`: the map keeps `4j` (`e = 0`), resp. `-4k`
(`e = 2`). -/
lemma D_F (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) :
    (Q : ℤ) * (F Q u y e n : ℤ) ^ 2 - ((s Q (F Q u y e n) : ℤ) + e) ^ 2
      = (Q : ℤ) * (n : ℤ) ^ 2 - ((s Q n : ℤ) + e) ^ 2 := by
  have h1z : 2 * (F Q u y e n : ℤ) = u * n + y * s Q n + y * e := by
    exact_mod_cast two_F H he hn
  have h2z : 2 * ((s Q (F Q u y e n) : ℤ) + e) = u * (s Q n + e) + Q * y * n := by
    exact_mod_cast s_F H he hn
  have hUz : (u : ℤ) ^ 2 = Q * y ^ 2 + 4 := by exact_mod_cast H.hu
  exact int_key Q u y n (s Q n + e) (F Q u y e n) (s Q (F Q u y e n) + e) hUz
    (by linarith) h2z

/-- The same invariant along the whole `F`-orbit of `n`; used for `rows_fixed`. -/
lemma D_iter (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) (h : ℕ) :
    (Q : ℤ) * ((F Q u y e)^[h] n : ℤ) ^ 2 - ((s Q ((F Q u y e)^[h] n) : ℤ) + e) ^ 2
      = (Q : ℤ) * (n : ℤ) ^ 2 - ((s Q n : ℤ) + e) ^ 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', D_F H he (F_iter_pos H he hn h), ih]

/-- The recurrence `F(F(n)) = u F(n) - n` (note, Theorem 1(c)), written without subtraction. -/
lemma F_F (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) :
    F Q u y e (F Q u y e n) + n = u * F Q u y e n := by
  have hF0 := lt_trans hn (F_pos H he hn)
  have h1z : 2 * (F Q u y e n : ℤ) = u * n + y * s Q n + y * e := by
    exact_mod_cast two_F H he hn
  have h2z : 2 * ((s Q (F Q u y e n) : ℤ) + e) = u * (s Q n + e) + Q * y * n := by
    exact_mod_cast s_F H he hn
  have h3z : 2 * (F Q u y e (F Q u y e n) : ℤ)
      = u * F Q u y e n + y * s Q (F Q u y e n) + y * e := by
    exact_mod_cast two_F H he hF0
  have hUz : (u : ℤ) ^ 2 = Q * y ^ 2 + 4 := by exact_mod_cast H.hu
  have h4 : 4 * (F Q u y e (F Q u y e n) : ℤ) + 4 * n = 4 * ((u : ℤ) * F Q u y e n) := by
    linear_combination 2 * h3z + (y : ℤ) * h2z - (u : ℤ) * h1z - (n : ℤ) * hUz
  have h5 : (F Q u y e (F Q u y e n) : ℤ) + n = (u : ℤ) * F Q u y e n := by linarith
  exact_mod_cast h5

/-! ### Monotonicity

`F(n + 1) ≥ F(n) + 2` (note, Lemma 7). So `F` is strictly increasing and omits infinitely many
integers, which is what makes the array well defined. -/

/-- `s(n + 1) ≥ s(n) + 1` for `n ≥ 1`. -/
lemma s_succ (H : Hyp Q u y) {n : ℕ} (hn : 0 < n) : s Q n + 1 ≤ s Q (n + 1) := by
  obtain ⟨hp, h1, h2⟩ := H.s_spec hn
  obtain ⟨hp', h1', h2'⟩ := H.s_spec (show 0 < n + 1 by omega)
  have hQp := H.Qpos
  by_contra hcon
  have h3 : s Q (n + 1) + 2 ≤ s Q n + 1 := by omega
  have h4 := Nat.mul_le_mul h3 h3
  have h5 : Q * n < s Q n := by nlinarith
  have h6 := Nat.mul_le_mul h5.le h5.le
  have h7 : Q * n * n ≤ Q * (Q * n * n) := Nat.le_mul_of_pos_left _ hQp
  nlinarith

/-- `F(n + 1) ≥ F(n) + 2` for all `n ≥ 0`. -/
lemma F_gap (H : Hyp Q u y) {e : ℕ} (he : e = 0 ∨ e = 2) (n : ℕ) :
    F Q u y e n + 2 ≤ F Q u y e (n + 1) := by
  have hlt := H.lt
  have hy := H.hy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : 2 * F Q u y e 0 = y * e := F_zero he
    have h1 := two_F H he (show 0 < 0 + 1 by omega)
    obtain ⟨hp, -, -⟩ := H.s_spec (show 0 < 0 + 1 by omega)
    have h2 : y ≤ y * s Q (0 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have h1 := two_F H he hn
    have h2 := two_F H he (show 0 < n + 1 by omega)
    have h3 := s_succ H hn
    have h4 := Nat.mul_le_mul_left y h3
    nlinarith

/-! ### The floor expression equals `F` -/

/-- `step Q u y c n = F(n)` (note, Lemma 6), for `c = 0, e = 0` and for `c = y, e = 2`. Writing
`√Q n = s + δ` with `0 < δ < 2`, both floors are computed from `δ`. -/
lemma step_eq (H : Hyp Q u y) {e c : ℕ} (he : e = 0 ∨ e = 2) (hc : 2 * c = y * e) (n : ℕ) :
    step Q u y c n = F Q u y e n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : 2 * F Q u y e 0 = y * e := F_zero he
    simp [step]
    omega
  obtain ⟨hp, h1, h2⟩ := H.s_spec hn
  have h2f := two_F H he hn
  have h2f0 := two_F H (e := 0) (Or.inl rfl) hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s Q n + n = 2 * m := ⟨(s Q n + n) / 2, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (Q : ℝ) * (n : ℝ) := ⟨_, rfl⟩
  have hx2 : x * x = Q * n * n := by
    rw [hx, mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg Q)]
    ring
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hs0 : (0 : ℝ) ≤ s Q n := by positivity
  have h1' : (s Q n : ℝ) * s Q n < Q * n * n := by exact_mod_cast h1
  have h2' : (Q : ℝ) * n * n < (s Q n + 2) * (s Q n + 2) := by exact_mod_cast h2
  have hsx : (s Q n : ℝ) < x := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hxs : x < s Q n + 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hm' : (s Q n : ℝ) + n = 2 * m := by exact_mod_cast hm
  have hf' : 2 * (F Q u y 0 n : ℝ) = u * n + y * s Q n := by
    have : 2 * F Q u y 0 n = u * n + y * s Q n := by omega
    exact_mod_cast this
  have e1 : (1 + Real.sqrt (Q : ℝ)) / 2 * (n : ℝ) = (x - s Q n) / 2 + ((m : ℤ) : ℝ) := by
    push_cast
    rw [hx]
    linarith
  have e2 : ((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2 * (n : ℝ)
      = (y : ℝ) * ((x - s Q n) / 2) + ((F Q u y 0 n : ℤ) : ℝ) := by
    push_cast
    rw [hx]
    linarith
  unfold step
  rw [e1, e2, Int.fract_add_intCast, Int.floor_add_intCast,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  simp
  omega

/-! ### The abstract dispersion argument

The proof of Theorem 2(i) of the note uses only four properties of the map, collected in `Good`.
`Good.isDispersion` derives the dispersion from them; `good` supplies them for `F`. -/

/-- The properties of a map `f` used in the dispersion argument: `f` is the floor expression
`step`; `f(n) > n` for `n ≥ 1`; `f(n+1) ≥ f(n) + 2`; `f(f(n)) = u f(n) - n` for `n ≥ 1`. -/
structure Good (Q u y c : ℕ) (f : ℕ → ℕ) : Prop where
  step_eq : ∀ n, step Q u y c n = f n
  pos : ∀ n, 0 < n → n < f n
  gap : ∀ n, f n + 2 ≤ f (n + 1)
  recur : ∀ n, 0 < n → f (f n) + n = u * f n

/-- `F` has these properties, for `e = 0` (`c = 0`) and for `e = 2` (`c = y`). -/
lemma good (H : Hyp Q u y) {e c : ℕ} (he : e = 0 ∨ e = 2) (hc : 2 * c = y * e) :
    Good Q u y c (F Q u y e) where
  step_eq := step_eq H he hc
  pos := fun _ hn ↦ F_pos H he hn
  gap := F_gap H he
  recur := fun _ hn ↦ F_F H he hn

/-- Finitely many values `σ 0, …, σ (g-1)` have a common strict upper bound. -/
lemma seed_bound (σ : ℕ → ℕ) (g : ℕ) : ∃ B, ∀ r, r < g → σ r < B := by
  induction g with
  | zero => exact ⟨0, fun r hr ↦ absurd hr (Nat.not_lt_zero r)⟩
  | succ g ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (σ g + 1), fun r hr ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | rfl
    · exact lt_of_lt_of_le (hB r h) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

namespace Good

variable {c : ℕ} {f : ℕ → ℕ}

/-- `f` is strictly increasing. -/
lemma mono (G : Good Q u y c f) : StrictMono f :=
  strictMono_nat_of_lt_succ (fun n ↦ by have := G.gap n; omega)

/-- Iterates of `f` at a positive integer are positive. -/
lemma iter_pos (G : Good Q u y c f) {n : ℕ} (hn : 0 < n) (h : ℕ) : 0 < f^[h] n := by
  induction h with
  | zero => simpa using hn
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact lt_trans ih (G.pos _ ih)

/-- A row is the orbit of its first term: `row a h = f^[h] a` for `a ≥ 1`. -/
lemma row_eq (G : Good Q u y c f) {a : ℕ} (ha : 0 < a) :
    ∀ h, row Q u y c a h = f^[h] a ∧ row Q u y c a (h + 1) = f^[h + 1] a := by
  intro h
  induction h with
  | zero => exact ⟨by simp [row], by simp [row, G.step_eq]⟩
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : f^[h + 1] a = f (f^[h] a) := Function.iterate_succ_apply' _ _ _
    have e2 : f^[h + 1 + 1] a = f (f (f^[h] a)) := by rw [Function.iterate_succ_apply', e1]
    have hr := G.recur _ (G.iter_pos ha h)
    rw [row, ih.1, ih.2, e2, e1]
    omega

/-- `f B + 1` is not a value of `f`. -/
lemma not_image (G : Good Q u y c f) (B : ℕ) : ∀ m, f m ≠ f B + 1 := by
  intro m hm
  rcases Nat.lt_or_ge B m with h | h
  · have h1 := G.mono.monotone (Nat.succ_le_of_lt h)
    have h2 := G.gap B
    simp only [Nat.succ_eq_add_one] at h1
    omega
  · have h1 := G.mono.monotone h
    omega

/-- Whatever the first terms `σ 0, …, σ (g-1)`, some positive integer lies on none of their
orbits (namely `f B + 1` for `B` larger than all of them). -/
lemma U_nonempty (G : Good Q u y c f) (σ : ℕ → ℕ) (g : ℕ) :
    {n : ℕ | 0 < n ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (σ r) ≠ n}.Nonempty := by
  obtain ⟨B, hB⟩ := seed_bound σ g
  refine ⟨f B + 1, Nat.succ_pos _, fun r hr h hh ↦ ?_⟩
  rcases h with _ | h
  · simp only [Function.iterate_zero, id_eq] at hh
    have := hB r hr
    have : B ≤ f B := G.mono.id_le B
    omega
  · rw [Function.iterate_succ_apply'] at hh
    exact G.not_image B _ hh

/-- The defining equation of `seed g` with rows written as orbits, assuming the earlier first
terms are positive. -/
lemma seed_def' (G : Good Q u y c f) (g : ℕ) (hpos : ∀ r, r < g → 0 < seed Q u y c r) :
    seed Q u y c g =
      sInf {n : ℕ | 0 < n ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ n} := by
  rw [seed.eq_1 Q u y c g]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun r hr h ↦ ?_⟩
    rw [← (G.row_eq (hpos r hr) h).1]
    exact h1 r hr h
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun r hr h ↦ ?_⟩
    rw [(G.row_eq (hpos r hr) h).1]
    exact h1 r hr h

/-- Every first term is positive. -/
lemma seed_pos (G : Good Q u y c f) : ∀ g, 0 < seed Q u y c g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    have hd := G.seed_def' g ih
    have hm := Nat.sInf_mem (G.U_nonempty (seed Q u y c) g)
    rw [← hd] at hm
    exact hm.1

/-- `seed g` is the least positive integer on none of the orbits `f^[h] (seed r)`, `r < g`. -/
lemma seed_def (G : Good Q u y c f) (g : ℕ) :
    seed Q u y c g =
      sInf {n : ℕ | 0 < n ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ n} :=
  G.seed_def' g (fun r _ ↦ G.seed_pos r)

/-- `seed g` is positive and lies in no earlier row. -/
lemma seed_mem (G : Good Q u y c f) (g : ℕ) :
    0 < seed Q u y c g ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ seed Q u y c g := by
  have hm := Nat.sInf_mem (G.U_nonempty (seed Q u y c) g)
  rw [← G.seed_def g] at hm
  exact hm

/-- Minimality: a positive `n` lying in no row before row `g` satisfies `seed g ≤ n`. -/
lemma seed_le (G : Good Q u y c f) {g n : ℕ} (hn : 0 < n)
    (h : ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ n) : seed Q u y c g ≤ n := by
  rw [G.seed_def]
  exact Nat.sInf_le ⟨hn, h⟩

/-- The first column is strictly increasing. -/
lemma seed_strictMono (G : Good Q u y c f) : StrictMono (seed Q u y c) := by
  apply strictMono_nat_of_lt_succ
  intro g
  obtain ⟨h0, h1⟩ := G.seed_mem (g + 1)
  have h2 : seed Q u y c g ≤ seed Q u y c (g + 1) :=
    G.seed_le h0 (fun r hr h ↦ h1 r (Nat.lt_succ_of_lt hr) h)
  have h3 := h1 g (Nat.lt_succ_self g) 0
  simp only [Function.iterate_zero, id_eq] at h3
  omega

/-- A first term is never a value `f m` with `m ≥ 1` (note, proof of Theorem 2,
"First terms"). -/
lemma seed_not_image (G : Good Q u y c f) (g : ℕ) {m : ℕ} (hm0 : 0 < m) :
    f m ≠ seed Q u y c g := by
  intro hm
  obtain ⟨h0, h1⟩ := G.seed_mem g
  have hlt : m < seed Q u y c g := by rw [← hm]; exact G.pos m hm0
  by_cases hcase : ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ m
  · have := G.seed_le hm0 hcase
    omega
  · push Not at hcase
    obtain ⟨r, hr, h, hh⟩ := hcase
    apply h1 r hr (h + 1)
    rw [Function.iterate_succ_apply', hh, hm]

/-- If `f^[h] (seed g) = f^[h'] (seed g')` with `h ≤ h'`, then `g = g'` and `h = h'`
(note, proof of Theorem 2, "Uniqueness"). -/
lemma uniq_aux (G : Good Q u y c f) {g g' h h' : ℕ} (hle : h ≤ h')
    (e : f^[h] (seed Q u y c g) = f^[h'] (seed Q u y c g')) : g = g' ∧ h = h' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Function.iterate_add_apply] at e
  have e' := (G.mono.injective.iterate h) e
  rcases d with _ | d
  · simp only [Function.iterate_zero, id_eq] at e'
    exact ⟨G.seed_strictMono.injective e', by omega⟩
  · rw [Function.iterate_succ_apply'] at e'
    exact absurd e'.symm (G.seed_not_image g (G.iter_pos (G.seed_pos g') d))

/-- `entry g h = f^[h] (seed g)`. -/
lemma entry_eq (G : Good Q u y c f) (g h : ℕ) :
    entry Q u y c g h = f^[h] (seed Q u y c g) :=
  (G.row_eq (G.seed_pos g) h).1

/-- The array built from a `Good` map is a dispersion (note, Theorem 2(i)). -/
theorem isDispersion (G : Good Q u y c f) : IsDispersion (entry Q u y c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [G.entry_eq]
    exact G.iter_pos (G.seed_pos g) h
  · intro a b hab
    simp only [G.entry_eq, Function.iterate_zero, id_eq]
    exact G.seed_strictMono hab
  · intro g
    apply strictMono_nat_of_lt_succ
    intro h
    rw [G.entry_eq, G.entry_eq, Function.iterate_succ_apply']
    exact G.pos _ (G.iter_pos (G.seed_pos g) h)
  · intro n hn
    have hex : ∃ r h : ℕ, f^[h] (seed Q u y c r) = n := by
      by_contra hcon
      push Not at hcon
      have h1 : seed Q u y c (n + 1) ≤ n := G.seed_le hn (fun r _ h ↦ hcon r h)
      have h2 : n + 1 ≤ seed Q u y c (n + 1) := G.seed_strictMono.id_le (n + 1)
      omega
    obtain ⟨r, h, hrh⟩ := hex
    refine ⟨(r, h), by simpa only [G.entry_eq] using hrh, ?_⟩
    rintro ⟨r', h'⟩ e
    simp only [G.entry_eq] at e
    rw [← hrh] at e
    rcases le_total h' h with hle | hle
    · obtain ⟨a, b⟩ := G.uniq_aux hle e
      rw [a, b]
    · obtain ⟨a, b⟩ := G.uniq_aux hle e.symm
      rw [a, b]
  · intro g r i h h1 h2
    simp only [G.entry_eq] at h1 h2 ⊢
    have a := G.mono h1
    have b := G.mono h2
    simp only [← Function.iterate_succ_apply'] at a b
    exact ⟨a, b⟩

end Good

/-! ### Application to `j` and `k`

The representation (1), `(j + k + 1)² - 4k = Q n²`, in terms of `s(n)`: `j + k - 1 = s(n)`,
`4j = Q n² - s(n)²`, `4k = (s(n) + 2)² - Q n²` (note, Lemma 4). -/

/-- `j = (Q n² - s(n)²)/4` is an integer with `0 < j ≤ s(n)`. -/
lemma jlem (H : Hyp Q u y) {n : ℕ} (hn : 0 < n) :
    ∃ j : ℤ, 4 * j = (Q : ℤ) * (n : ℤ) ^ 2 - (s Q n : ℤ) ^ 2 ∧ 0 < j ∧ j ≤ (s Q n : ℤ) := by
  obtain ⟨hp, h1, h2⟩ := H.s_spec hn
  obtain ⟨a, b, -, -, hb⟩ := H.dec
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s Q n + n = 2 * k := ⟨(s Q n + n) / 2, by omega⟩
  have hk' : (s Q n : ℤ) = 2 * k - n := by omega
  have hbz : (Q : ℤ) = 4 * b + 1 := by exact_mod_cast hb
  have h1z : (s Q n : ℤ) * s Q n < Q * n * n := by exact_mod_cast h1
  have h2z : (Q : ℤ) * n * n < (s Q n + 2) * (s Q n + 2) := by exact_mod_cast h2
  have h4 : 4 * ((b : ℤ) * n * n + k * n - k * k) = (Q : ℤ) * (n : ℤ) ^ 2 - (s Q n : ℤ) ^ 2 := by
    rw [hk', hbz]
    ring
  exact ⟨b * n * n + k * n - k * k, h4, by nlinarith, by nlinarith⟩

/-- Any solution of (1) in positive integers has `j + k - 1 = s(n)` and `4j = Q n² - s(n)²`. -/
lemma repr_s (H : Hyp Q u y) {n : ℕ} (hn : 0 < n) {j k : ℤ} (hj : 0 < j) (hk : 0 < k)
    (h : (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2) :
    j + k - 1 = (s Q n : ℤ) ∧ 4 * j = (Q : ℤ) * (n : ℤ) ^ 2 - (s Q n : ℤ) ^ 2 := by
  obtain ⟨a, b, -, -, hb⟩ := H.dec
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + k - 1 by linarith)
  have e1 : (t : ℤ) * t = Q * n * n - 4 * j := by rw [← ht]; linear_combination h
  have e2 : ((t : ℤ) + 2) * (t + 2) = Q * n * n + 4 * k := by rw [← ht]; linear_combination h
  have hbz : (Q : ℤ) = 4 * b + 1 := by exact_mod_cast hb
  have hE : Even ((t : ℤ) * t - n * n) :=
    ⟨2 * (b * n * n - j), by linear_combination e1 + (n : ℤ) * n * hbz⟩
  have hpar : (t + n) % 2 = 0 := by
    simp only [Int.even_sub, Int.even_mul, or_self, Int.even_coe_nat, Nat.even_iff] at hE
    omega
  have hs : s Q n = t := by
    apply H.s_unique hn hpar
    · have : (t : ℤ) * t < Q * n * n := by linarith
      exact_mod_cast this
    · have : (Q : ℤ) * n * n < (t + 2) * (t + 2) := by linarith
      exact_mod_cast this
  rw [hs]
  exact ⟨ht, by linear_combination e1⟩

/-- If `4j = Q n₁² - s(n₁)²`, then `n₁` has a representation (1) with this `j` and some
`k₁ > 0`. -/
lemma mk_k (H : Hyp Q u y) {n1 : ℕ} (hn1 : 0 < n1) (j : ℤ)
    (h4 : 4 * j = (Q : ℤ) * (n1 : ℤ) ^ 2 - (s Q n1 : ℤ) ^ 2) :
    ∃ k1 : ℤ, 0 < k1 ∧ (j + k1 + 1) ^ 2 - 4 * k1 = (Q : ℤ) * (n1 : ℤ) ^ 2 := by
  obtain ⟨-, -, h2⟩ := H.s_spec hn1
  have h2z : (Q : ℤ) * n1 * n1 < (s Q n1 + 2) * (s Q n1 + 2) := by exact_mod_cast h2
  exact ⟨s Q n1 + 1 - j, by nlinarith, by linear_combination h4⟩

/-- If `4k = (s(n₁) + 2)² - Q n₁²`, then `n₁` has a representation (1) with this `k` and some
`j₁ > 0`. -/
lemma mk_j (H : Hyp Q u y) {n1 : ℕ} (hn1 : 0 < n1) (k : ℤ)
    (h4 : 4 * k = ((s Q n1 : ℤ) + 2) ^ 2 - (Q : ℤ) * (n1 : ℤ) ^ 2) :
    ∃ j1 : ℤ, 0 < j1 ∧ (j1 + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n1 : ℤ) ^ 2 := by
  obtain ⟨-, h1, -⟩ := H.s_spec hn1
  have h1z : (s Q n1 : ℤ) * s Q n1 < Q * n1 * n1 := by exact_mod_cast h1
  exact ⟨s Q n1 + 1 - k, by nlinarith, by linear_combination (-1 : ℤ) * h4⟩

end Helpers

/-! ## Part I, main results

Stated with the hypotheses written out, for any positive solution `(u, y)`. -/

/-- Every `n ≥ 1` has exactly one representation `(j + k + 1)² - 4k = Q n²` with `j, k` positive
integers (note, Lemma 4; the uniqueness assertion of Kimberling's Theorem 2). -/
theorem repr_unique (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) (hn : 0 < n) :
    ∃! jk : ℤ × ℤ, 0 < jk.1 ∧ 0 < jk.2 ∧
      (jk.1 + jk.2 + 1) ^ 2 - 4 * jk.2 = (Q : ℤ) * (n : ℤ) ^ 2 := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  obtain ⟨j, h4, hj0, hjs⟩ := jlem H hn
  refine ⟨(j, (s Q n : ℤ) + 1 - j), ⟨hj0, ?_, ?_⟩, ?_⟩
  · dsimp only
    linarith
  · dsimp only
    linear_combination h4
  · rintro ⟨j', k'⟩ ⟨hj', hk', h'⟩
    dsimp only at hj' hk' h'
    obtain ⟨e1, e2⟩ := repr_s H hn hj' hk' h'
    rw [Prod.mk.injEq]
    constructor <;> linarith

/-- The fixed-j map keeps `j` (note, Theorem 1(a); the main assertion of Kimberling's
Conjecture 1): if `(j, k)` is the representation of `n`, then `n₁ = step Q u y 0 n` has a
representation with the same `j`. The printed form is `conjecture1_paper`. -/
theorem conjecture1 (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) (hn : 0 < n) (j k : ℤ) (hj : 0 < j) (hk : 0 < k)
    (h : (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2) :
    ∃ k₁ : ℤ, 0 < k₁ ∧
      (j + k₁ + 1) ^ 2 - 4 * k₁ = (Q : ℤ) * (step Q u y 0 n : ℤ) ^ 2 := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  have G := good H (e := 0) (c := 0) (Or.inl rfl) (by simp)
  rw [G.step_eq]
  obtain ⟨e1, e2⟩ := repr_s H hn hj hk h
  have hD := D_F H (e := 0) (Or.inl rfl) hn
  push_cast at hD
  exact mk_k H (lt_trans hn (F_pos H (Or.inl rfl) hn)) j (by linarith)

/-- The fixed-k map keeps `k` (note, Theorem 1(b); the main assertion of Kimberling's
Conjecture 2): if `(j, k)` is the representation of `n`, then `n₁ = step Q u y y n` has a
representation with the same `k`. The printed form is `conjecture2_paper`. -/
theorem conjecture2 (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) (hn : 0 < n) (j k : ℤ) (hj : 0 < j) (hk : 0 < k)
    (h : (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2) :
    ∃ j₁ : ℤ, 0 < j₁ ∧
      (j₁ + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (step Q u y y n : ℤ) ^ 2 := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  have G := good H (e := 2) (c := y) (Or.inr rfl) (by ring)
  rw [G.step_eq]
  obtain ⟨e1, e2⟩ := repr_s H hn hj hk h
  have hD := D_F H (e := 2) (Or.inr rfl) hn
  push_cast at hD
  have e3 : ((s Q n : ℤ) + 2) ^ 2 = (j + k + 1) ^ 2 := by rw [← e1]; ring
  exact mk_j H (lt_trans hn (F_pos H (Or.inr rfl) hn)) k (by linarith)

/-- The recurrence `n₂ = u n₁ - n` for both maps (note, Theorem 1(c); Kimberling's (21) with
coefficient `u`), written without subtraction. -/
theorem recurrence (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) (hn : 0 < n) :
    step Q u y 0 (step Q u y 0 n) + n = u * step Q u y 0 n ∧
    step Q u y y (step Q u y y n) + n = u * step Q u y y n := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  have G0 := good H (e := 0) (c := 0) (Or.inl rfl) (by simp)
  have Gy := good H (e := 2) (c := y) (Or.inr rfl) (by ring)
  constructor
  · simp only [G0.step_eq]
    exact G0.recur n hn
  · simp only [Gy.step_eq]
    exact Gy.recur n hn

/-- The fixed-j and fixed-k arrays are dispersions (note, Theorem 2(i); the conjecture that
closes Kimberling's Section 6). -/
theorem dispersion (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4) :
    IsDispersion (entry Q u y 0) ∧ IsDispersion (entry Q u y y) := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  exact ⟨(good H (e := 0) (c := 0) (Or.inl rfl) (by simp)).isDispersion,
    (good H (e := 2) (c := y) (Or.inr rfl) (by ring)).isDispersion⟩

/-- All entries of a row of the fixed-j array have the same `j`; all entries of a row of the
fixed-k array have the same `k` (note, Theorem 2(ii)). Two rows may have the same value. -/
theorem rows_fixed (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4) :
    (∀ g : ℕ, ∃ j : ℤ, 0 < j ∧ ∀ h : ℕ, ∃ k : ℤ, 0 < k ∧
      (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (entry Q u y 0 g h : ℤ) ^ 2) ∧
    (∀ g : ℕ, ∃ k : ℤ, 0 < k ∧ ∀ h : ℕ, ∃ j : ℤ, 0 < j ∧
      (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (entry Q u y y g h : ℤ) ^ 2) := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  have G0 := good H (e := 0) (c := 0) (Or.inl rfl) (by simp)
  have Gy := good H (e := 2) (c := y) (Or.inr rfl) (by ring)
  constructor
  · intro g
    have ha := G0.seed_pos g
    obtain ⟨j, h4, hj0, -⟩ := jlem H ha
    refine ⟨j, hj0, fun h ↦ ?_⟩
    rw [G0.entry_eq]
    have hD := D_iter H (e := 0) (Or.inl rfl) ha h
    push_cast at hD
    exact mk_k H (F_iter_pos H (Or.inl rfl) ha h) j (by linarith)
  · intro g
    have ha := Gy.seed_pos g
    obtain ⟨j, h4, hj0, hjs⟩ := jlem H ha
    refine ⟨(s Q (seed Q u y y g) : ℤ) + 1 - j, by linarith, fun h ↦ ?_⟩
    rw [Gy.entry_eq]
    have hD := D_iter H (e := 2) (Or.inr rfl) ha h
    push_cast at hD
    exact mk_j H (F_iter_pos H (Or.inr rfl) ha h) _ (by linarith)

end KimberlingDispersion

/-!
# Part II: the statements in the paper's own form

Part II defines the paper's `(u, y)` (`leastU`, `leastY`), expresses `j` and `k` by the printed
formulas (5), (6) (`paperJ`, `paperK`, `theorem2`), states the step maps as integer floor
expressions (`step_floor`) and Conjectures 1 and 2 as printed (`conjecture1_paper`,
`conjecture2_paper`), and identifies `seed`/`row`/`entry` with the paper's construction of the
arrays (`PaperStart`, `paper_arrays`). These theorems hold for every positive solution `(u, y)`.
`kimberling_general` collects the results for the least one; `kimberling_Q13` is the case
`Q = 13`.
-/

namespace KimberlingDispersion

/-! ### Existence of `(u, y)` -/

/-- If `Q` is not a perfect square then `u² - 4 = Q y²` has a solution with `y > 0`
(twice a solution of Pell's equation). No congruence condition on `Q` is needed here. -/
theorem exists_pell (Q : ℕ) (hsq : ¬ IsSquare Q) :
    ∃ u y : ℕ, 0 < y ∧ u ^ 2 = Q * y ^ 2 + 4 := by
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with rfl | h
    · exact absurd ⟨0, rfl⟩ hsq
    · exact h
  have hsqz : ¬ IsSquare (Q : ℤ) := by
    rintro ⟨r, hr⟩
    apply hsq
    refine ⟨r.natAbs, ?_⟩
    have := congrArg Int.natAbs hr
    simpa [Int.natAbs_mul] using this
  obtain ⟨x, y, hxy, hy⟩ :=
    Pell.exists_of_not_isSquare (d := (Q : ℤ)) (by exact_mod_cast hQ0) hsqz
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) ^ 2 = x ^ 2 :=
    ⟨x.natAbs, by rw [Int.natCast_natAbs, sq_abs]⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℕ, 0 < b ∧ (b : ℤ) ^ 2 = y ^ 2 :=
    ⟨y.natAbs, Int.natAbs_pos.mpr hy, by rw [Int.natCast_natAbs, sq_abs]⟩
  refine ⟨2 * a, 2 * b, by omega, ?_⟩
  have h : (2 * (a : ℤ)) ^ 2 = (Q : ℤ) * (2 * (b : ℤ)) ^ 2 + 4 := by
    rw [mul_pow, mul_pow, ha, hb]
    linarith
  exact_mod_cast h

/-- Conversely, for `Q ≡ 1 (mod 4)`, a solution with `y > 0` forces `Q` to be a nonsquare. -/
theorem not_isSquare_of_pell (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y)
    (hu : u ^ 2 = Q * y ^ 2 + 4) : ¬ IsSquare Q := by
  rintro ⟨r, hr⟩
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  exact H.not_sq (n := 1) (r := r) one_pos (by rw [hr]; ring)

/-- The paper's `u`: the least positive integer `x` such that `x² - 4 = Q y²` for some positive
integer `y`. Such `x` exist when `Q` is not a square (`leastU_spec`), so the `sInf` is a
minimum. -/
noncomputable def leastU (Q : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ ∃ y : ℕ, 0 < y ∧ x ^ 2 = Q * y ^ 2 + 4}

/-- The positive `y` belonging to `leastU Q`. -/
noncomputable def leastY (Q : ℕ) : ℕ :=
  sInf {y : ℕ | 0 < y ∧ leastU Q ^ 2 = Q * y ^ 2 + 4}

/-- `leastU Q`, `leastY Q` are a positive solution, and `leastU Q` is the least `u`. -/
theorem leastU_spec (Q : ℕ) (hsq : ¬ IsSquare Q) :
    0 < leastU Q ∧ 0 < leastY Q ∧ leastU Q ^ 2 = Q * leastY Q ^ 2 + 4 ∧
      ∀ x z : ℕ, 0 < x → 0 < z → x ^ 2 = Q * z ^ 2 + 4 → leastU Q ≤ x := by
  obtain ⟨u, y, hy, hu⟩ := exists_pell Q hsq
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at hu
    · exact h
  have hm : leastU Q ∈ {x : ℕ | 0 < x ∧ ∃ y : ℕ, 0 < y ∧ x ^ 2 = Q * y ^ 2 + 4} :=
    Nat.sInf_mem ⟨u, hu0, y, hy, hu⟩
  obtain ⟨hU0, y', hy', huy'⟩ := hm
  have hm2 : leastY Q ∈ {y : ℕ | 0 < y ∧ leastU Q ^ 2 = Q * y ^ 2 + 4} :=
    Nat.sInf_mem ⟨y', hy', huy'⟩
  exact ⟨hU0, hm2.1, hm2.2, fun x z hx hz h ↦ Nat.sInf_le ⟨hx, z, hz, h⟩⟩

/-! ### The paper's closed formulas -/

/-- The paper's `Q₁ = √Q / 2`. -/
noncomputable def Q₁ (Q : ℕ) : ℝ := Real.sqrt (Q : ℝ) / 2

/-- Right-hand side of (5) in Theorem 2; also the expression for `j₁` printed in Conjecture 2. -/
noncomputable def paperJ (Q n : ℕ) : ℝ :=
  if n % 2 = 1 then
    (Q₁ Q * (n : ℝ)) ^ 2 - (((⌊(1 : ℝ) / 2 + Q₁ Q * (n : ℝ)⌋ : ℤ) : ℝ) - 1 / 2) ^ 2
  else
    (Q₁ Q * (n : ℝ)) ^ 2 - ((⌊Q₁ Q * (n : ℝ)⌋ : ℤ) : ℝ) ^ 2

/-- Right-hand side of (6) in Theorem 2; also the expression for `k₁` printed in Conjecture 1. -/
noncomputable def paperK (Q n : ℕ) : ℝ :=
  if n % 2 = 1 then
    (((⌊(1 : ℝ) / 2 + Q₁ Q * (n : ℝ)⌋ : ℤ) : ℝ) + 1 / 2) ^ 2 - (Q₁ Q * (n : ℝ)) ^ 2
  else
    (1 + ((⌊Q₁ Q * (n : ℝ)⌋ : ℤ) : ℝ)) ^ 2 - (Q₁ Q * (n : ℝ)) ^ 2

/-- The printed formulas in terms of `s = s(n)` (note, Remark 5): `4 paperJ = Q n² - s²` and
`4 paperK = (s + 2)² - Q n²`. For odd `n`, `s + 2 = 2⌊Q₁ n + 1/2⌋ + 1`; for even `n`,
`s + 2 = 2⌊Q₁ n⌋ + 2`. -/
lemma paper_eq {Q u y : ℕ} (H : Hyp Q u y) {n : ℕ} (hn : 0 < n) :
    4 * paperJ Q n = (Q : ℝ) * (n : ℝ) ^ 2 - (s Q n : ℝ) ^ 2 ∧
      4 * paperK Q n = ((s Q n : ℝ) + 2) ^ 2 - (Q : ℝ) * (n : ℝ) ^ 2 := by
  obtain ⟨hp, h1, h2⟩ := H.s_spec hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (Q : ℝ) * (n : ℝ) := ⟨_, rfl⟩
  have hx2 : x * x = Q * n * n := by
    rw [hx, mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg Q)]
    ring
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hs0 : (0 : ℝ) ≤ s Q n := by positivity
  have h1' : (s Q n : ℝ) * s Q n < Q * n * n := by exact_mod_cast h1
  have h2' : (Q : ℝ) * n * n < (s Q n + 2) * (s Q n + 2) := by exact_mod_cast h2
  have hsx : (s Q n : ℝ) < x := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hxs : x < s Q n + 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have e : Q₁ Q * (n : ℝ) = x / 2 := by
    rw [hx, Q₁]
    ring
  unfold paperJ paperK
  rw [e]
  split_ifs with hodd
  · obtain ⟨h, hh⟩ : ∃ h : ℕ, s Q n + 1 = 2 * h := ⟨(s Q n + 1) / 2, by omega⟩
    have hh' : (s Q n : ℝ) = 2 * h - 1 := by
      have : ((s Q n + 1 : ℕ) : ℝ) = ((2 * h : ℕ) : ℝ) := by rw [hh]
      push_cast at this
      linarith
    have hfl : ⌊(1 : ℝ) / 2 + x / 2⌋ = (h : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl, hh']
    push_cast
    constructor
    · linear_combination hx2
    · linear_combination (-1 : ℝ) * hx2
  · obtain ⟨h, hh⟩ : ∃ h : ℕ, s Q n = 2 * h := ⟨s Q n / 2, by omega⟩
    have hh' : (s Q n : ℝ) = 2 * h := by exact_mod_cast hh
    have hfl : ⌊x / 2⌋ = (h : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl, hh']
    push_cast
    constructor
    · linear_combination hx2
    · linear_combination (-1 : ℝ) * hx2

/-- Any positive representation is given by the paper's formulas (5), (6). -/
lemma paper_repr {Q u y : ℕ} (H : Hyp Q u y) {n : ℕ} (hn : 0 < n) {j k : ℤ} (hj : 0 < j)
    (hk : 0 < k) (h : (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2) :
    (j : ℝ) = paperJ Q n ∧ (k : ℝ) = paperK Q n := by
  obtain ⟨e1, e2⟩ := repr_s H hn hj hk h
  obtain ⟨p1, p2⟩ := paper_eq H hn
  have e1' : (j : ℝ) + k - 1 = (s Q n : ℝ) := by exact_mod_cast e1
  have e2' : 4 * (j : ℝ) = (Q : ℝ) * (n : ℝ) ^ 2 - (s Q n : ℝ) ^ 2 := by exact_mod_cast e2
  constructor
  · linear_combination (1 / 4 : ℝ) * e2' - (1 / 4 : ℝ) * p1
  · linear_combination (-1 / 4 : ℝ) * p2 - (1 / 4 : ℝ) * e2' + e1'

/-- **Kimberling's Theorem 2** (`Q ≡ 1 mod 4`, `Q` nonsquare): for `n ≥ 1`, equation (1) has exactly one
solution in positive integers `j, k`, and it is given by the floor formulas (5) and (6)
(note, Lemma 4 and Remark 5). -/
theorem theorem2 (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) (hn : 0 < n) :
    ∃ j k : ℤ, 0 < j ∧ 0 < k ∧ (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2 ∧
      (j : ℝ) = paperJ Q n ∧ (k : ℝ) = paperK Q n ∧
      ∀ j' k' : ℤ, 0 < j' → 0 < k' → (j' + k' + 1) ^ 2 - 4 * k' = (Q : ℤ) * (n : ℤ) ^ 2 →
        j' = j ∧ k' = k := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  obtain ⟨⟨j, k⟩, ⟨hj, hk, h⟩, huniq⟩ := repr_unique Q u y hQ hy hu n hn
  dsimp only at hj hk h
  obtain ⟨pj, pk⟩ := paper_repr H hn hj hk h
  refine ⟨j, k, hj, hk, h, pj, pk, fun j' k' hj' hk' h' ↦ ?_⟩
  have := huniq (j', k') ⟨hj', hk', h'⟩
  rw [Prod.mk.injEq] at this
  exact this

/-- As an integer, `step Q u y c n = ⌊r n⌋ - ⌊y f(n)⌋ + c`: the floor difference is
nonnegative. -/
lemma step_int {Q u y : ℕ} (H : Hyp Q u y) (c n : ℕ) :
    (step Q u y c n : ℤ) =
      ⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
        ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋ + (c : ℤ) := by
  have hyu : (y : ℝ) ≤ u := by
    have h := H.lt
    have : y ≤ u := by omega
    exact_mod_cast this
  have hsq := Real.sqrt_nonneg (Q : ℝ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have ha : (0 : ℝ) ≤ ((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ) := by positivity
  have hfl : (0 : ℝ) ≤ ⌊((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ := by
    exact_mod_cast Int.floor_nonneg.mpr ha
  have hfr : Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))
      ≤ ((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ) := by
    have := Int.self_sub_floor (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))
    linarith
  have h1 := mul_le_mul_of_nonneg_left hfr hy0
  have h2 : (y : ℝ) * (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))
      ≤ (((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyu) hn0]
  have hnn : 0 ≤ ⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
      ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋ :=
    sub_nonneg.mpr (Int.floor_mono (le_trans h1 h2))
  unfold step
  rw [Nat.cast_add, Int.toNat_of_nonneg hnn]

/-- The step maps as integers, in the form printed in Conjectures 1 and 2:
`n₁ = ⌊r n⌋ - ⌊y f(n)⌋` and `n₁ = ⌊r n⌋ - ⌊y f(n)⌋ + y`, with `r = (u + y √Q)/2` and
`f(n)` the fractional part of `(1 + √Q) n / 2`. -/
theorem step_floor (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) :
    (step Q u y 0 n : ℤ) =
      ⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
        ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋ ∧
    (step Q u y y n : ℤ) =
      ⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
        ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋ + (y : ℤ) := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  refine ⟨?_, step_int H y n⟩
  rw [step_int H 0 n]
  simp

/-- **Kimberling's Conjecture 1 in its printed form**, with coefficient `u` in (21) (note,
Theorem 1(a),(c) and Remark 5). Let `n, j, k` satisfy (2), `(j + k - 1)² + 4j = Q n²`, and let
`n₁ = ⌊r n⌋ - ⌊y f(n)⌋` (this is `step Q u y 0 n`, by `step_floor`). Then `n₁ > 0`; the printed
expression `k₁ = paperK Q n₁` is a positive integer with `(j + k₁ - 1)² + 4j = Q n₁²` (stated
with `k₁ ∈ ℤ` and again as an equation in `ℝ`); and `n₂ = u n₁ - n`. -/
theorem conjecture1_paper (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) (hn : 0 < n) (j k : ℤ) (hj : 0 < j) (hk : 0 < k)
    (h : (j + k - 1) ^ 2 + 4 * j = (Q : ℤ) * (n : ℤ) ^ 2) :
    0 < step Q u y 0 n ∧
    (∃ k₁ : ℤ, 0 < k₁ ∧ (k₁ : ℝ) = paperK Q (step Q u y 0 n) ∧
      (j + k₁ - 1) ^ 2 + 4 * j = (Q : ℤ) * (step Q u y 0 n : ℤ) ^ 2) ∧
    ((j : ℝ) + paperK Q (step Q u y 0 n) - 1) ^ 2 + 4 * (j : ℝ)
      = (Q : ℝ) * (step Q u y 0 n : ℝ) ^ 2 ∧
    (step Q u y 0 (step Q u y 0 n) : ℤ) = (u : ℤ) * (step Q u y 0 n : ℤ) - (n : ℤ) := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  have G := good H (e := 0) (c := 0) (Or.inl rfl) (by simp)
  have h' : (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2 := by linear_combination h
  obtain ⟨k₁, hk₁, hk₁e⟩ := conjecture1 Q u y hQ hy hu n hn j k hj hk h'
  have hpos : 0 < step Q u y 0 n := by
    rw [G.step_eq]
    exact lt_trans hn (F_pos H (Or.inl rfl) hn)
  obtain ⟨-, pk⟩ := paper_repr H hpos hj hk₁ hk₁e
  have hk2 : (j + k₁ - 1) ^ 2 + 4 * j = (Q : ℤ) * (step Q u y 0 n : ℤ) ^ 2 := by
    linear_combination hk₁e
  refine ⟨hpos, ⟨k₁, hk₁, pk, hk2⟩, ?_, ?_⟩
  · rw [← pk]
    exact_mod_cast hk2
  · have hr := (recurrence Q u y hQ hy hu n hn).1
    have hz : ((step Q u y 0 (step Q u y 0 n) + n : ℕ) : ℤ) = ((u * step Q u y 0 n : ℕ) : ℤ) := by
      rw [hr]
    push_cast at hz
    linarith

/-- **Kimberling's Conjecture 2 in its printed form**, with coefficient `u` in (21) (note,
Theorem 1(b),(c) and Remark 5). Let `n, j, k` satisfy (1), `(j + k + 1)² - 4k = Q n²`, and let
`n₁ = ⌊r n⌋ - ⌊y f(n)⌋ + y` (this is `step Q u y y n`, by `step_floor`). Then `n₁ > 0`; the
printed expression `j₁ = paperJ Q n₁` is a positive integer with `(j₁ + k + 1)² - 4k = Q n₁²`
(stated with `j₁ ∈ ℤ` and again as an equation in `ℝ`); and `n₂ = u n₁ - n`. -/
theorem conjecture2_paper (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4)
    (n : ℕ) (hn : 0 < n) (j k : ℤ) (hj : 0 < j) (hk : 0 < k)
    (h : (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2) :
    0 < step Q u y y n ∧
    (∃ j₁ : ℤ, 0 < j₁ ∧ (j₁ : ℝ) = paperJ Q (step Q u y y n) ∧
      (j₁ + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (step Q u y y n : ℤ) ^ 2) ∧
    (paperJ Q (step Q u y y n) + (k : ℝ) + 1) ^ 2 - 4 * (k : ℝ)
      = (Q : ℝ) * (step Q u y y n : ℝ) ^ 2 ∧
    (step Q u y y (step Q u y y n) : ℤ) = (u : ℤ) * (step Q u y y n : ℤ) - (n : ℤ) := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  have G := good H (e := 2) (c := y) (Or.inr rfl) (by ring)
  obtain ⟨j₁, hj₁, hj₁e⟩ := conjecture2 Q u y hQ hy hu n hn j k hj hk h
  have hpos : 0 < step Q u y y n := by
    rw [G.step_eq]
    exact lt_trans hn (F_pos H (Or.inr rfl) hn)
  obtain ⟨pj, -⟩ := paper_repr H hpos hj₁ hk hj₁e
  refine ⟨hpos, ⟨j₁, hj₁, pj, hj₁e⟩, ?_, ?_⟩
  · rw [← pj]
    exact_mod_cast hj₁e
  · have hr := (recurrence Q u y hQ hy hu n hn).2
    have hz : ((step Q u y y (step Q u y y n) + n : ℕ) : ℤ) = ((u * step Q u y y n : ℕ) : ℤ) := by
      rw [hr]
    push_cast at hz
    linarith

/-! ### The paper's construction of the arrays (Sections 4 and 5)

The paper partitions the positive integers into classes `S₁, S₂, …` (`Sᵢ` = all `n'` having the
same `j` (resp. `k`) as the least positive integer not in an earlier class). Inside a class it
takes the least element, generates its sequence (`x₂ = step x₁`, then
`x_i = u x_{i-1} - x_{i-2}`; this is the sequence of `step`-iterates of `x₁`), then the
least element of the class not on a sequence already generated, and so on. Finally all the
sequences are arranged so that their first terms increase.

So `n` is the first term of a row iff `n` does not lie on the sequence generated by a smaller
row-start of its own class. This is `PaperStart R f n` with `R` = "same class" and `f` the step.
`paper_arrays` shows the row-starts are exactly the values of `seed` (which is strictly
increasing), so the paper's array is `entry`. The proof is the "Comparison" paragraph in the
note's proof of Theorem 2. -/

/-- `a` and `b` have the same `j` in their representations (1). -/
def SameJ (Q a b : ℕ) : Prop :=
  ∃ j k k' : ℤ, 0 < j ∧ 0 < k ∧ 0 < k' ∧
    (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (a : ℤ) ^ 2 ∧
    (j + k' + 1) ^ 2 - 4 * k' = (Q : ℤ) * (b : ℤ) ^ 2

/-- `a` and `b` have the same `k` in their representations (1). -/
def SameK (Q a b : ℕ) : Prop :=
  ∃ k j j' : ℤ, 0 < k ∧ 0 < j ∧ 0 < j' ∧
    (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (a : ℤ) ^ 2 ∧
    (j' + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (b : ℤ) ^ 2

/-- `n` is the first term of a row in the paper's construction: it is positive and is not on the
sequence generated (by iterating `f`) from any smaller row-start `b` of the same class. -/
def PaperStart (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ b : ℕ, (hb : b < n) → PaperStart R f b → R b n → ∀ h : ℕ, f^[h] b ≠ n
termination_by n

namespace Good

variable {Q u y c : ℕ} {f : ℕ → ℕ}

/-- The paper's row 1 (here row 0) starts at 1. -/
lemma seed_zero (G : Good Q u y c f) : seed Q u y c 0 = 1 := by
  have h1 : seed Q u y c 0 ≤ 1 :=
    G.seed_le one_pos (fun r hr ↦ absurd hr (Nat.not_lt_zero r))
  have h2 := G.seed_pos 0
  omega

/-- The first column consists exactly of the positive integers not of the form `f m`, `m ≥ 1`. -/
lemma seed_range (G : Good Q u y c f) (n : ℕ) :
    (∃ g, seed Q u y c g = n) ↔ 0 < n ∧ ∀ m, 0 < m → f m ≠ n := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨G.seed_pos g, fun m hm ↦ G.seed_not_image g hm⟩
  · rintro ⟨hn, hni⟩
    obtain ⟨⟨g, h⟩, hgh, -⟩ := G.isDispersion.2.2.2.1 n hn
    simp only [G.entry_eq] at hgh
    rcases h with _ | h
    · exact ⟨g, by simpa using hgh⟩
    · rw [Function.iterate_succ_apply'] at hgh
      exact absurd hgh (hni _ (G.iter_pos (G.seed_pos g) h))

/-- If every orbit of `f` stays in the class of its first term, then the paper's row-starts are
exactly the positive integers that are not values `f m`, `m ≥ 1`. -/
lemma start_iff (G : Good Q u y c f) (R : ℕ → ℕ → Prop)
    (hR : ∀ a, 0 < a → ∀ h, R a (f^[h] a)) (n : ℕ) :
    PaperStart R f n ↔ 0 < n ∧ ∀ m, 0 < m → f m ≠ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hd := PaperStart.eq_1 R f n
    constructor
    · intro hs
      rw [hd] at hs
      obtain ⟨hn, hs⟩ := hs
      refine ⟨hn, fun m hm hmn ↦ ?_⟩
      have hmlt : m < n := by rw [← hmn]; exact G.pos m hm
      obtain ⟨⟨g, h⟩, hgh, -⟩ := G.isDispersion.2.2.2.1 m hm
      simp only [G.entry_eq] at hgh
      have hb0 := G.seed_pos g
      have hble : seed Q u y c g ≤ m := by
        rw [← hgh]
        exact (G.mono.iterate h).id_le _
      have hblt : seed Q u y c g < n := lt_of_le_of_lt hble hmlt
      have hbs : PaperStart R f (seed Q u y c g) :=
        (ih _ hblt).mpr ((G.seed_range _).mp ⟨g, rfl⟩)
      have hit : f^[h + 1] (seed Q u y c g) = n := by
        rw [Function.iterate_succ_apply', hgh, hmn]
      have hRb : R (seed Q u y c g) n := by
        rw [← hit]
        exact hR _ hb0 _
      exact hs _ hblt hbs hRb (h + 1) hit
    · rintro ⟨hn, hni⟩
      rw [hd]
      refine ⟨hn, fun b hb hsb _ h hh ↦ ?_⟩
      rcases h with _ | h
      · simp only [Function.iterate_zero, id_eq] at hh
        omega
      · rw [Function.iterate_succ_apply'] at hh
        have hb0 : 0 < b := by
          rw [PaperStart.eq_1] at hsb
          exact hsb.1
        exact hni _ (G.iter_pos hb0 h) hh

end Good

/-- The row recurrence (by definition of `row`): `x_{h+2} = u x_{h+1} - x_h`. -/
theorem entry_rec (Q u y c g h : ℕ) :
    entry Q u y c g (h + 2) = u * entry Q u y c g (h + 1) - entry Q u y c g h := rfl

/-- The second term of a row is the step of the first (by definition of `row`). -/
theorem entry_one (Q u y c g : ℕ) :
    entry Q u y c g 1 = step Q u y c (entry Q u y c g 0) := rfl

/-- The first term of a row is its seed (by definition of `row`). -/
theorem entry_zero (Q u y c g : ℕ) : entry Q u y c g 0 = seed Q u y c g := rfl

/-- All iterates of the fixed-j map at `a ≥ 1` have the same `j` as `a`. -/
lemma sameJ_iter {Q u y : ℕ} (H : Hyp Q u y) {a : ℕ} (ha : 0 < a) (h : ℕ) :
    SameJ Q a ((F Q u y 0)^[h] a) := by
  obtain ⟨j, h4, hj0, -⟩ := jlem H ha
  obtain ⟨k, hk, hke⟩ := mk_k H ha j h4
  have hD := D_iter H (e := 0) (Or.inl rfl) ha h
  push_cast at hD
  obtain ⟨k', hk', hke'⟩ := mk_k H (F_iter_pos H (Or.inl rfl) ha h) j (by linarith)
  exact ⟨j, k, k', hj0, hk, hk', hke, hke'⟩

/-- All iterates of the fixed-k map at `a ≥ 1` have the same `k` as `a`. -/
lemma sameK_iter {Q u y : ℕ} (H : Hyp Q u y) {a : ℕ} (ha : 0 < a) (h : ℕ) :
    SameK Q a ((F Q u y 2)^[h] a) := by
  obtain ⟨j, h4, hj0, hjs⟩ := jlem H ha
  have hk0 : 0 < (s Q a : ℤ) + 1 - j := by linarith
  obtain ⟨j₀, hj₀, hje⟩ := mk_j H ha ((s Q a : ℤ) + 1 - j) (by linarith)
  have hD := D_iter H (e := 2) (Or.inr rfl) ha h
  push_cast at hD
  obtain ⟨j', hj', hje'⟩ :=
    mk_j H (F_iter_pos H (Or.inr rfl) ha h) ((s Q a : ℤ) + 1 - j) (by linarith)
  exact ⟨_, j₀, j', hk0, hj₀, hj', hje, hje'⟩

/-- **The arrays `entry` are the paper's arrays** (note, Theorem 2(iii)). For the fixed-j array
(`c = 0`, classes = same `j`) and for the fixed-k array (`c = y`, classes = same `k`): the first
row starts at `1`; the first column is strictly increasing; its terms are exactly the paper's
row-starts (`PaperStart`), and exactly the positive integers not of the form `step m` with
`m ≥ 1`. For every `c`: the first term of a row is its `seed`, the second term is the step of the
first, and `x_{h+2} = u x_{h+1} - x_h`. -/
theorem paper_arrays (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4) :
    (seed Q u y 0 0 = 1 ∧ StrictMono (seed Q u y 0) ∧
      (∀ n : ℕ, (∃ g, seed Q u y 0 g = n) ↔ PaperStart (SameJ Q) (step Q u y 0) n) ∧
      (∀ n : ℕ, (∃ g, seed Q u y 0 g = n) ↔ 0 < n ∧ ∀ m, 0 < m → step Q u y 0 m ≠ n)) ∧
    (seed Q u y y 0 = 1 ∧ StrictMono (seed Q u y y) ∧
      (∀ n : ℕ, (∃ g, seed Q u y y g = n) ↔ PaperStart (SameK Q) (step Q u y y) n) ∧
      (∀ n : ℕ, (∃ g, seed Q u y y g = n) ↔ 0 < n ∧ ∀ m, 0 < m → step Q u y y m ≠ n)) ∧
    (∀ c g : ℕ, entry Q u y c g 0 = seed Q u y c g ∧
      entry Q u y c g 1 = step Q u y c (entry Q u y c g 0) ∧
      ∀ h : ℕ, entry Q u y c g (h + 2) = u * entry Q u y c g (h + 1) - entry Q u y c g h) := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  have G0 := good H (e := 0) (c := 0) (Or.inl rfl) (by simp)
  have Gy := good H (e := 2) (c := y) (Or.inr rfl) (by ring)
  have e0 : step Q u y 0 = F Q u y 0 := funext G0.step_eq
  have ey : step Q u y y = F Q u y 2 := funext Gy.step_eq
  refine ⟨⟨G0.seed_zero, G0.seed_strictMono, fun n ↦ ?_, fun n ↦ ?_⟩,
    ⟨Gy.seed_zero, Gy.seed_strictMono, fun n ↦ ?_, fun n ↦ ?_⟩,
    fun c g ↦ ⟨rfl, rfl, fun h ↦ rfl⟩⟩
  · rw [e0, G0.start_iff (SameJ Q) (fun a ha h ↦ sameJ_iter H ha h) n]
    exact G0.seed_range n
  · rw [e0]
    exact G0.seed_range n
  · rw [ey, Gy.start_iff (SameK Q) (fun a ha h ↦ sameK_iter H ha h) n]
    exact Gy.seed_range n
  · rw [ey]
    exact Gy.seed_range n

/-! ### The headline theorem -/

/-- **Kimberling's Section 6 for every nonsquare `Q ≡ 1 (mod 4)`.** Let `u` be the least
positive integer `x` with `x² - 4 = Q y²` for some positive integer `y`, and `y` that integer
(the paper's `u` and `y`). Then:

0. `(u, y)` is a positive solution and `u` is least (`leastU_spec`);
1. Kimberling's Theorem 2: every `n ≥ 1` has a unique representation `(j + k + 1)² - 4k = Q n²`
   with `j, k` positive integers, given by the printed formulas (5), (6) (`repr_unique`,
   `paper_repr`; note, Lemma 4 and Remark 5);
2. Conjecture 1 as printed, with coefficient `u` in (21) (`conjecture1_paper`; note, Theorem 1);
3. Conjecture 2 as printed, with coefficient `u` in (21) (`conjecture2_paper`; note, Theorem 1);
4. the fixed-j and fixed-k arrays are dispersions (`dispersion`; note, Theorem 2(i));
5. each row of the fixed-j array has a single `j`, each row of the fixed-k array a single `k`
   (`rows_fixed`; note, Theorem 2(ii));
6. the step maps are the printed floor expressions (`step_floor`) and the arrays are the
   paper's arrays (`paper_arrays`; note, Theorem 2(iii)). -/
theorem kimberling_general (Q : ℕ) (hQ : Q % 4 = 1) (hsq : ¬ IsSquare Q) :
    ∀ u y : ℕ, u = leastU Q → y = leastY Q →
    -- 0. the paper's `(u, y)`
    (0 < u ∧ 0 < y ∧ u ^ 2 = Q * y ^ 2 + 4 ∧
      ∀ x z : ℕ, 0 < x → 0 < z → x ^ 2 = Q * z ^ 2 + 4 → u ≤ x) ∧
    -- 1. Theorem 2: unique representation, closed formulas
    (∀ n : ℕ, 0 < n →
      (∃! jk : ℤ × ℤ, 0 < jk.1 ∧ 0 < jk.2 ∧
        (jk.1 + jk.2 + 1) ^ 2 - 4 * jk.2 = (Q : ℤ) * (n : ℤ) ^ 2) ∧
      ∀ j k : ℤ, 0 < j → 0 < k → (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2 →
        (j : ℝ) = paperJ Q n ∧ (k : ℝ) = paperK Q n) ∧
    -- 2. Conjecture 1 (`n₁ = step Q u y 0 n`, `k₁ = paperK Q n₁`)
    (∀ n : ℕ, 0 < n → ∀ j k : ℤ, 0 < j → 0 < k →
      (j + k - 1) ^ 2 + 4 * j = (Q : ℤ) * (n : ℤ) ^ 2 →
      0 < step Q u y 0 n ∧
      (∃ k₁ : ℤ, 0 < k₁ ∧ (k₁ : ℝ) = paperK Q (step Q u y 0 n) ∧
        (j + k₁ - 1) ^ 2 + 4 * j = (Q : ℤ) * (step Q u y 0 n : ℤ) ^ 2) ∧
      ((j : ℝ) + paperK Q (step Q u y 0 n) - 1) ^ 2 + 4 * (j : ℝ)
        = (Q : ℝ) * (step Q u y 0 n : ℝ) ^ 2 ∧
      (step Q u y 0 (step Q u y 0 n) : ℤ) = (u : ℤ) * (step Q u y 0 n : ℤ) - (n : ℤ)) ∧
    -- 3. Conjecture 2 (`n₁ = step Q u y y n`, `j₁ = paperJ Q n₁`)
    (∀ n : ℕ, 0 < n → ∀ j k : ℤ, 0 < j → 0 < k →
      (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n : ℤ) ^ 2 →
      0 < step Q u y y n ∧
      (∃ j₁ : ℤ, 0 < j₁ ∧ (j₁ : ℝ) = paperJ Q (step Q u y y n) ∧
        (j₁ + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (step Q u y y n : ℤ) ^ 2) ∧
      (paperJ Q (step Q u y y n) + (k : ℝ) + 1) ^ 2 - 4 * (k : ℝ)
        = (Q : ℝ) * (step Q u y y n : ℝ) ^ 2 ∧
      (step Q u y y (step Q u y y n) : ℤ) = (u : ℤ) * (step Q u y y n : ℤ) - (n : ℤ)) ∧
    -- 4. both arrays are dispersions
    (IsDispersion (entry Q u y 0) ∧ IsDispersion (entry Q u y y)) ∧
    -- 5. rows have a fixed `j` (resp. `k`)
    ((∀ g : ℕ, ∃ j : ℤ, 0 < j ∧ ∀ h : ℕ, ∃ k : ℤ, 0 < k ∧
        (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (entry Q u y 0 g h : ℤ) ^ 2) ∧
      (∀ g : ℕ, ∃ k : ℤ, 0 < k ∧ ∀ h : ℕ, ∃ j : ℤ, 0 < j ∧
        (j + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (entry Q u y y g h : ℤ) ^ 2)) ∧
    -- 6. the step maps are the printed expressions, and the arrays are the paper's arrays
    (∀ n : ℕ,
      (step Q u y 0 n : ℤ) =
        ⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
          ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋ ∧
      (step Q u y y n : ℤ) =
        ⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
          ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋ + (y : ℤ)) ∧
    (seed Q u y 0 0 = 1 ∧ StrictMono (seed Q u y 0) ∧
      (∀ n : ℕ, (∃ g, seed Q u y 0 g = n) ↔ PaperStart (SameJ Q) (step Q u y 0) n) ∧
      (∀ n : ℕ, (∃ g, seed Q u y 0 g = n) ↔ 0 < n ∧ ∀ m, 0 < m → step Q u y 0 m ≠ n)) ∧
    (seed Q u y y 0 = 1 ∧ StrictMono (seed Q u y y) ∧
      (∀ n : ℕ, (∃ g, seed Q u y y g = n) ↔ PaperStart (SameK Q) (step Q u y y) n) ∧
      (∀ n : ℕ, (∃ g, seed Q u y y g = n) ↔ 0 < n ∧ ∀ m, 0 < m → step Q u y y m ≠ n)) ∧
    (∀ c g : ℕ, entry Q u y c g 0 = seed Q u y c g ∧
      entry Q u y c g 1 = step Q u y c (entry Q u y c g 0) ∧
      ∀ h : ℕ, entry Q u y c g (h + 2) = u * entry Q u y c g (h + 1) - entry Q u y c g h) := by
  rintro u y rfl rfl
  obtain ⟨hu0, hy, hu, hmin⟩ := leastU_spec Q hsq
  have H : Hyp Q (leastU Q) (leastY Q) := ⟨hQ, hy, hu⟩
  obtain ⟨pa0, pay, parow⟩ := paper_arrays Q _ _ hQ hy hu
  exact ⟨⟨hu0, hy, hu, hmin⟩,
    fun n hn ↦ ⟨repr_unique Q _ _ hQ hy hu n hn, fun j k hj hk h ↦ paper_repr H hn hj hk h⟩,
    fun n hn j k hj hk h ↦ conjecture1_paper Q _ _ hQ hy hu n hn j k hj hk h,
    fun n hn j k hj hk h ↦ conjecture2_paper Q _ _ hQ hy hu n hn j k hj hk h,
    dispersion Q _ _ hQ hy hu,
    rows_fixed Q _ _ hQ hy hu,
    fun n ↦ step_floor Q _ _ hQ hy hu n,
    pa0, pay, parow⟩

/-! ### The case `Q = 13` (OEIS A120862, A120863) -/

/-- For `Q = 13` the paper's pair is `(u, y) = (11, 3)`. -/
theorem leastU_13 : leastU 13 = 11 ∧ leastY 13 = 3 := by
  have hU : leastU 13 = 11 := by
    have hmem : leastU 13 ∈ {x : ℕ | 0 < x ∧ ∃ y : ℕ, 0 < y ∧ x ^ 2 = 13 * y ^ 2 + 4} :=
      Nat.sInf_mem ⟨11, by norm_num, 3, by norm_num, by norm_num⟩
    have hle : leastU 13 ≤ 11 := Nat.sInf_le ⟨by norm_num, 3, by norm_num, by norm_num⟩
    obtain ⟨hx0, y, hy0, hxy⟩ := hmem
    generalize leastU 13 = x at *
    by_contra hne
    have hx10 : x ≤ 10 := by omega
    have hx2 : x ^ 2 ≤ 10 ^ 2 := Nat.pow_le_pow_left hx10 2
    have hy3 : y < 3 := by
      by_contra hcon
      have hy2 : 3 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases x <;> interval_cases y <;> omega
  refine ⟨hU, ?_⟩
  have hmem : leastY 13 ∈ {y : ℕ | 0 < y ∧ leastU 13 ^ 2 = 13 * y ^ 2 + 4} :=
    Nat.sInf_mem ⟨3, by norm_num, by norm_num [hU]⟩
  obtain ⟨hy0, hy⟩ := hmem
  rw [hU] at hy
  generalize leastY 13 = z at *
  have hz : z ≤ 3 := by
    by_contra hcon
    have hz2 : 4 ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  interval_cases z <;> omega

/-- **`Q = 13`.** The paper's `(u, y)` is `(11, 3)`; the fixed-j array (A120862, Example 5) and the
fixed-k array (A120863, Example 6) are dispersions; their rows satisfy `x_{h+2} = 11 x_{h+1} - x_h`
(the printed (21) would give `22 x_{h+1} - x_h`), and the step maps satisfy `n₂ = 11 n₁ - n`;
the first rows of the two arrays begin `1, 10, 109` and `1, 13, 142`. -/
theorem kimberling_Q13 :
    leastU 13 = 11 ∧ leastY 13 = 3 ∧
    IsDispersion (entry 13 11 3 0) ∧ IsDispersion (entry 13 11 3 3) ∧
    (∀ g h : ℕ, entry 13 11 3 0 g (h + 2) = 11 * entry 13 11 3 0 g (h + 1) - entry 13 11 3 0 g h) ∧
    (∀ g h : ℕ, entry 13 11 3 3 g (h + 2) = 11 * entry 13 11 3 3 g (h + 1) - entry 13 11 3 3 g h) ∧
    (∀ n : ℕ, 0 < n → step 13 11 3 0 (step 13 11 3 0 n) + n = 11 * step 13 11 3 0 n ∧
      step 13 11 3 3 (step 13 11 3 3 n) + n = 11 * step 13 11 3 3 n) ∧
    (entry 13 11 3 0 0 0 = 1 ∧ entry 13 11 3 0 0 1 = 10 ∧ entry 13 11 3 0 0 2 = 109) ∧
    (entry 13 11 3 3 0 0 = 1 ∧ entry 13 11 3 3 0 1 = 13 ∧ entry 13 11 3 3 0 2 = 142) := by
  have hQ : 13 % 4 = 1 := by norm_num
  have hy : 0 < 3 := by norm_num
  have hu : 11 ^ 2 = 13 * 3 ^ 2 + 4 := by norm_num
  have H : Hyp 13 11 3 := ⟨hQ, hy, hu⟩
  have G0 := good H (e := 0) (c := 0) (Or.inl rfl) (by simp)
  have G3 := good H (e := 2) (c := 3) (Or.inr rfl) (by ring)
  have hs1 : s 13 1 = 3 := H.s_unique (n := 1) (t := 3) one_pos (by norm_num) (by norm_num)
    (by norm_num)
  have a0 : entry 13 11 3 0 0 0 = 1 := G0.seed_zero
  have a1 : entry 13 11 3 0 0 1 = 10 := by
    show step 13 11 3 0 (entry 13 11 3 0 0 0) = 10
    rw [a0, G0.step_eq]
    simp [F, hs1]
  have a2 : entry 13 11 3 0 0 2 = 109 := by
    show 11 * entry 13 11 3 0 0 1 - entry 13 11 3 0 0 0 = 109
    simp [a0, a1]
  have b0 : entry 13 11 3 3 0 0 = 1 := G3.seed_zero
  have b1 : entry 13 11 3 3 0 1 = 13 := by
    show step 13 11 3 3 (entry 13 11 3 3 0 0) = 13
    rw [b0, G3.step_eq]
    simp [F, hs1]
  have b2 : entry 13 11 3 3 0 2 = 142 := by
    show 11 * entry 13 11 3 3 0 1 - entry 13 11 3 3 0 0 = 142
    simp [b0, b1]
  exact ⟨leastU_13.1, leastU_13.2, (dispersion 13 11 3 hQ hy hu).1, (dispersion 13 11 3 hQ hy hu).2,
    fun g h ↦ rfl, fun g h ↦ rfl, fun n hn ↦ recurrence 13 11 3 hQ hy hu n hn,
    ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩

/-- The hypotheses of `kimberling_general` at `Q = 13` with `(u, y) = (11, 3)`. -/
theorem kimberling_Q13_hyp :
    13 % 4 = 1 ∧ ¬ IsSquare 13 ∧ 11 = leastU 13 ∧ 3 = leastY 13 :=
  ⟨by norm_num, not_isSquare_of_pell 13 11 3 (by norm_num) (by norm_num) (by norm_num),
    leastU_13.1.symm, leastU_13.2.symm⟩

/- `kimberling_general` specializes to `Q = 13`, `(u, y) = (11, 3)`. -/
example := kimberling_general 13 kimberling_Q13_hyp.1 kimberling_Q13_hyp.2.1 11 3
  kimberling_Q13_hyp.2.2.1 kimberling_Q13_hyp.2.2.2

end KimberlingDispersion

/-!
# Comparison with the second formulation

Part A (above) is a copy of `Full.lean` through the end of Part II (its comments also mention
`dispersion_K93`, which is in `Full.lean` only). Part B is a copy of the
definitions and statements of `blind/Blind.lean`, a formulation of Section 6 written from
Kimberling's papers alone. Part C settles every statement of Part B from the theorems of Part A:
ten are proved, and the two that use the printed coefficient `2u` in recurrence (21) are proved
false.
-/

/-! # Part B: the definitions and statements of `blind/Blind.lean` -/

namespace Blind

open Real

/-- Equation (1): (j+k+1)^2 - 4k = Q n^2. -/
def Eq1 (Q n j k : ℕ) : Prop := ((j : ℤ) + k + 1) ^ 2 - 4 * k = Q * (n : ℤ) ^ 2

/-- Equation (2): (j+k-1)^2 + 4j = Q n^2. -/
def Eq2 (Q n j k : ℕ) : Prop := ((j : ℤ) + k - 1) ^ 2 + 4 * j = Q * (n : ℤ) ^ 2

/-- u is the least positive x with x^2 - 4 = Q y'^2 for some positive y', and y is such a
witness for u. -/
def IsFund (Q u y : ℕ) : Prop :=
  IsLeast {x : ℕ | 0 < x ∧ ∃ y' : ℕ, 0 < y' ∧ (x : ℤ) ^ 2 - 4 = Q * (y' : ℤ) ^ 2} u ∧
    0 < y ∧ (u : ℤ) ^ 2 - 4 = Q * (y : ℤ) ^ 2

/-- r = (u + y √Q)/2. -/
noncomputable def rr (Q u y : ℕ) : ℝ := ((u : ℝ) + y * √(Q : ℝ)) / 2

/-- f(n) = fractional part of (1+√Q) n / 2. -/
noncomputable def ff (Q : ℕ) (n : ℤ) : ℝ := Int.fract ((1 + √(Q : ℝ)) * (n : ℝ) / 2)

/-- Q₁ = √Q / 2. -/
noncomputable def Q1 (Q : ℕ) : ℝ := √(Q : ℝ) / 2

/-- n ↦ n₁ of Conjecture 1: ⌊r n⌋ - ⌊y f(n)⌋. -/
noncomputable def stepJ (Q u y : ℕ) (n : ℤ) : ℤ :=
  ⌊rr Q u y * (n : ℝ)⌋ - ⌊(y : ℝ) * ff Q n⌋

/-- n ↦ n₁ of Conjecture 2: ⌊r n⌋ - ⌊y f(n)⌋ + y. -/
noncomputable def stepK (Q u y : ℕ) (n : ℤ) : ℤ :=
  ⌊rr Q u y * (n : ℝ)⌋ - ⌊(y : ℝ) * ff Q n⌋ + y

/-- The printed parity formula for k (formula (6), used for k₁ in Conjecture 1). -/
noncomputable def kOf (Q : ℕ) (n : ℤ) : ℝ :=
  if Odd n then ((⌊1 / 2 + Q1 Q * (n : ℝ)⌋ : ℝ) + 1 / 2) ^ 2 - (Q1 Q * (n : ℝ)) ^ 2
  else (1 + (⌊Q1 Q * (n : ℝ)⌋ : ℝ)) ^ 2 - (Q1 Q * (n : ℝ)) ^ 2

/-- The printed parity formula for j (formula (5), used for j₁ in Conjecture 2). -/
noncomputable def jOf (Q : ℕ) (n : ℤ) : ℝ :=
  if Odd n then (Q1 Q * (n : ℝ)) ^ 2 - ((⌊1 / 2 + Q1 Q * (n : ℝ)⌋ : ℝ) - 1 / 2) ^ 2
  else (Q1 Q * (n : ℝ)) ^ 2 - (⌊Q1 Q * (n : ℝ)⌋ : ℝ) ^ 2

/-! ## B1: Conjecture 1 as printed -/

/-- B1. Conjecture 1, first assertion, as printed (equation in ℝ). -/
def B1_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq2 Q n j k →
    ((j : ℝ) + kOf Q (stepJ Q u y n) - 1) ^ 2 + 4 * (j : ℝ)
      = (Q : ℝ) * ((stepJ Q u y n : ℤ) : ℝ) ^ 2

/-- B1s. Stronger reading: n₁ is positive and k₁ is a positive integer, and (2) holds
for (n₁, j, k₁) as an integer equation. -/
def B1s_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq2 Q n j k →
    0 < stepJ Q u y n ∧
    ∃ k₁ : ℕ, 0 < k₁ ∧ (k₁ : ℝ) = kOf Q (stepJ Q u y n) ∧
      Eq2 Q (stepJ Q u y n).toNat j k₁

/-! ## B2: Conjecture 2 as printed -/

/-- B2. Conjecture 2, first assertion, as printed (equation in ℝ). -/
def B2_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq1 Q n j k →
    (jOf Q (stepK Q u y n) + (k : ℝ) + 1) ^ 2 - 4 * (k : ℝ)
      = (Q : ℝ) * ((stepK Q u y n : ℤ) : ℝ) ^ 2

/-- B2s. Stronger reading: n₁ positive, j₁ a positive integer, (1) holds in ℤ. -/
def B2s_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq1 Q n j k →
    0 < stepK Q u y n ∧
    ∃ j₁ : ℕ, 0 < j₁ ∧ (j₁ : ℝ) = jOf Q (stepK Q u y n) ∧
      Eq1 Q (stepK Q u y n).toNat j₁ k

/-! ## B3: the recurrence for n₂ -/

/-- B3 (fixed j), as printed via (21): n₂ = 2u n₁ - n. -/
def B3J_2u_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq2 Q n j k →
    stepJ Q u y (stepJ Q u y n) = 2 * (u : ℤ) * stepJ Q u y n - n

/-- B3 (fixed j), coefficient u: n₂ = u n₁ - n. -/
def B3J_u_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq2 Q n j k →
    stepJ Q u y (stepJ Q u y n) = (u : ℤ) * stepJ Q u y n - n

/-- B3 (fixed k), as printed via (21): n₂ = 2u n₁ - n. -/
def B3K_2u_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq1 Q n j k →
    stepK Q u y (stepK Q u y n) = 2 * (u : ℤ) * stepK Q u y n - n

/-- B3 (fixed k), coefficient u: n₂ = u n₁ - n. -/
def B3K_u_stmt : Prop :=
  ∀ Q u y n j k : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y →
    0 < n → 0 < j → 0 < k → Eq1 Q n j k →
    stepK Q u y (stepK Q u y n) = (u : ℤ) * stepK Q u y n - n

/-! ## B4: the arrays -/

/-- T for the fixed-j array as a map on ℕ. -/
noncomputable def stepJN (Q u y : ℕ) (n : ℕ) : ℕ := (stepJ Q u y n).toNat

/-- T for the fixed-k array as a map on ℕ. -/
noncomputable def stepKN (Q u y : ℕ) (n : ℕ) : ℕ := (stepK Q u y n).toNat

/-- v and w lie in the same set S_i of the fixed-j construction: same j in (2). -/
def SameJ (Q v w : ℕ) : Prop :=
  ∃ j k k' : ℕ, 0 < j ∧ 0 < k ∧ 0 < k' ∧ Eq2 Q v j k ∧ Eq2 Q w j k'

/-- v and w lie in the same set S_i of the fixed-k construction: same k in (1). -/
def SameK (Q v w : ℕ) : Prop :=
  ∃ k j j' : ℕ, 0 < k ∧ 0 < j ∧ 0 < j' ∧ Eq1 Q v j k ∧ Eq1 Q w j' k

/-- w is the first term of a row of the fixed-j array. -/
def IsStartJ (Q u y : ℕ) (w : ℕ) : Prop :=
  0 < w ∧ ∀ v m : ℕ, 0 < v → v < w → SameJ Q v w → (stepJN Q u y)^[m] v ≠ w

/-- w is the first term of a row of the fixed-k array. -/
def IsStartK (Q u y : ℕ) (w : ℕ) : Prop :=
  0 < w ∧ ∀ v m : ℕ, 0 < v → v < w → SameK Q v w → (stepKN Q u y)^[m] v ≠ w

/-- The fixed-j array; `arrJ Q u y g h` is the paper's entry in row g+1, column h+1. -/
noncomputable def arrJ (Q u y : ℕ) (g h : ℕ) : ℕ :=
  (stepJN Q u y)^[h] (Nat.nth (IsStartJ Q u y) g)

/-- The fixed-k array; `arrK Q u y g h` is the paper's entry in row g+1, column h+1. -/
noncomputable def arrK (Q u y : ℕ) (g h : ℕ) : ℕ :=
  (stepKN Q u y)^[h] (Nat.nth (IsStartK Q u y) g)

/-- Kimberling 1993, (D1)-(D4), for a 0-indexed array `a` (a g h = b_{g+1,h+1}). -/
def IsDispersion93 (a : ℕ → ℕ → ℕ) : Prop :=
  (∀ g h, 0 < a g h) ∧
  -- (D1) the first column is strictly increasing
  StrictMono (fun g => a g 0) ∧
  ∃ s : ℕ → ℕ,
    -- (s_k), k ≥ 1, strictly increasing
    (∀ k, 1 ≤ k → s k < s (k + 1)) ∧
    -- (D2) b_12 = s_1 ≥ 2
    (a 0 1 = s 1 ∧ 2 ≤ s 1) ∧
    -- (D3) the complement of {b_i1} is {s_k}
    ({n : ℕ | 0 < n ∧ ∀ g, a g 0 ≠ n} = {n : ℕ | ∃ k, 1 ≤ k ∧ s k = n}) ∧
    -- (D4) b_ij = s_{b_{i,j-1}} for j ≥ 3 if i = 1 and for j ≥ 2 if i ≥ 2
    (∀ h, 1 ≤ h → a 0 (h + 1) = s (a 0 h)) ∧
    (∀ g, 1 ≤ g → ∀ h, a g (h + 1) = s (a g h))

/-- Kimberling 1993, (I1)-(I4), for a 0-indexed array. -/
def IsInterspersion93 (a : ℕ → ℕ → ℕ) : Prop :=
  -- (I1) the rows comprise a partition of the positive integers
  ((∀ g h, 0 < a g h) ∧ ∀ n : ℕ, 0 < n → ∃! p : ℕ × ℕ, a p.1 p.2 = n) ∧
  -- (I2) every row is increasing
  (∀ g, StrictMono (a g)) ∧
  -- (I3) every column is increasing
  (∀ h, StrictMono (fun g => a g h)) ∧
  -- (I4) any two rows interlace
  (∀ g g' : ℕ, g ≠ g' → ∀ p q : ℕ, a g p < a g' q → a g' q < a g (p + 1) →
    a g (p + 1) < a g' (q + 1) ∧ a g' (q + 1) < a g (p + 2))

def B4J_D_stmt : Prop :=
  ∀ Q u y : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y → IsDispersion93 (arrJ Q u y)

def B4J_I_stmt : Prop :=
  ∀ Q u y : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y → IsInterspersion93 (arrJ Q u y)

def B4K_D_stmt : Prop :=
  ∀ Q u y : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y → IsDispersion93 (arrK Q u y)

def B4K_I_stmt : Prop :=
  ∀ Q u y : ℕ, Q % 4 = 1 → ¬ IsSquare Q → IsFund Q u y → IsInterspersion93 (arrK Q u y)

end Blind

/-! # Part C: each statement of Part B, proved (or refuted) from the theorems of Part A -/

namespace BlindCompare

open KimberlingDispersion

variable {Q u y : ℕ}

/-! ## Dictionary between Part B and Part A -/

lemma hyp_of_fund (hQ : Q % 4 = 1) (h : Blind.IsFund Q u y) : Hyp Q u y := by
  obtain ⟨-, hy, hu⟩ := h
  refine ⟨hQ, hy, ?_⟩
  have : ((u ^ 2 : ℕ) : ℤ) = ((Q * y ^ 2 + 4 : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

lemma stepJ_eq (H : Hyp Q u y) (n : ℕ) :
    Blind.stepJ Q u y (n : ℤ) = (step Q u y 0 n : ℤ) := by
  rw [step_int H 0 n]
  unfold Blind.stepJ Blind.rr Blind.ff
  have e : (1 + Real.sqrt (Q : ℝ)) * (n : ℝ) / 2 = ((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ) := by
    ring
  simp only [Int.cast_natCast, Nat.cast_zero, add_zero]
  rw [e]

lemma stepK_eq (H : Hyp Q u y) (n : ℕ) :
    Blind.stepK Q u y (n : ℤ) = (step Q u y y n : ℤ) := by
  rw [step_int H y n]
  unfold Blind.stepK Blind.rr Blind.ff
  have e : (1 + Real.sqrt (Q : ℝ)) * (n : ℝ) / 2 = ((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ) := by
    ring
  simp only [Int.cast_natCast]
  rw [e]

lemma kOf_eq (Q m : ℕ) : Blind.kOf Q (m : ℤ) = paperK Q m := by
  have ho : Odd (m : ℤ) ↔ m % 2 = 1 := by rw [Int.odd_iff]; omega
  unfold Blind.kOf paperK Blind.Q1 Q₁
  simp only [Int.cast_natCast, ho]

lemma jOf_eq (Q m : ℕ) : Blind.jOf Q (m : ℤ) = paperJ Q m := by
  have ho : Odd (m : ℤ) ↔ m % 2 = 1 := by rw [Int.odd_iff]; omega
  unfold Blind.jOf paperJ Blind.Q1 Q₁
  simp only [Int.cast_natCast, ho]

/-! ## B1 -/

theorem B1_proved : Blind.B1_stmt := by
  intro Q u y n j k hQ _ hF hn hj hk h
  have H := hyp_of_fund hQ hF
  obtain ⟨_, _, h3, _⟩ := conjecture1_paper Q u y hQ H.hy H.hu n hn j k
    (by exact_mod_cast hj) (by exact_mod_cast hk) h
  rw [stepJ_eq H, kOf_eq]
  simp only [Int.cast_natCast] at h3 ⊢
  exact h3

theorem B1s_proved : Blind.B1s_stmt := by
  intro Q u y n j k hQ _ hF hn hj hk h
  have H := hyp_of_fund hQ hF
  obtain ⟨hpos, ⟨k₁, hk₁, pk, hk2⟩, _, _⟩ := conjecture1_paper Q u y hQ H.hy H.hu n hn j k
    (by exact_mod_cast hj) (by exact_mod_cast hk) h
  rw [stepJ_eq H]
  lift k₁ to ℕ using hk₁.le
  refine ⟨by exact_mod_cast hpos, k₁, by exact_mod_cast hk₁, ?_, ?_⟩
  · rw [kOf_eq]
    exact_mod_cast pk
  · rw [Int.toNat_natCast]
    exact hk2

/-! ## B2 -/

theorem B2_proved : Blind.B2_stmt := by
  intro Q u y n j k hQ _ hF hn hj hk h
  have H := hyp_of_fund hQ hF
  obtain ⟨_, _, h3, _⟩ := conjecture2_paper Q u y hQ H.hy H.hu n hn j k
    (by exact_mod_cast hj) (by exact_mod_cast hk) h
  rw [stepK_eq H, jOf_eq]
  simp only [Int.cast_natCast] at h3 ⊢
  exact h3

theorem B2s_proved : Blind.B2s_stmt := by
  intro Q u y n j k hQ _ hF hn hj hk h
  have H := hyp_of_fund hQ hF
  obtain ⟨hpos, ⟨j₁, hj₁, pj, hj2⟩, _, _⟩ := conjecture2_paper Q u y hQ H.hy H.hu n hn j k
    (by exact_mod_cast hj) (by exact_mod_cast hk) h
  rw [stepK_eq H]
  lift j₁ to ℕ using hj₁.le
  refine ⟨by exact_mod_cast hpos, j₁, by exact_mod_cast hj₁, ?_, ?_⟩
  · rw [jOf_eq]
    exact_mod_cast pj
  · rw [Int.toNat_natCast]
    exact hj2

/-! ## B3, coefficient u -/

theorem B3J_u_proved : Blind.B3J_u_stmt := by
  intro Q u y n j k hQ _ hF hn hj hk h
  have H := hyp_of_fund hQ hF
  obtain ⟨_, _, _, h4⟩ := conjecture1_paper Q u y hQ H.hy H.hu n hn j k
    (by exact_mod_cast hj) (by exact_mod_cast hk) h
  rw [stepJ_eq H, stepJ_eq H]
  exact h4

theorem B3K_u_proved : Blind.B3K_u_stmt := by
  intro Q u y n j k hQ _ hF hn hj hk h
  have H := hyp_of_fund hQ hF
  obtain ⟨_, _, _, h4⟩ := conjecture2_paper Q u y hQ H.hy H.hu n hn j k
    (by exact_mod_cast hj) (by exact_mod_cast hk) h
  rw [stepK_eq H, stepK_eq H]
  exact h4

/-! ## B3, coefficient 2u (as printed): refuted at Q = 5, (u, y) = (3, 1), n = j = k = 1 -/

lemma fund5 : Blind.IsFund 5 3 1 := by
  refine ⟨⟨⟨by norm_num, 1, by norm_num, by norm_num⟩, ?_⟩, by norm_num, by norm_num⟩
  rintro x ⟨hx, y', hy', hxy⟩
  by_contra hc
  have hx2 : x ≤ 2 := by omega
  have hy1 : (1 : ℤ) ≤ (y' : ℤ) := by exact_mod_cast hy'
  interval_cases x <;> push_cast at hxy <;> nlinarith

theorem B3J_2u_false : ¬ Blind.B3J_2u_stmt := by
  intro h
  have hQ : 5 % 4 = 1 := by norm_num
  have hns : ¬ IsSquare 5 := not_isSquare_of_pell 5 3 1 (by norm_num) (by norm_num) (by norm_num)
  have hE : Blind.Eq2 5 1 1 1 := by unfold Blind.Eq2; norm_num
  have H := hyp_of_fund hQ fund5
  have h1 := h 5 3 1 1 1 1 hQ hns fund5 one_pos one_pos one_pos hE
  have h2 := B3J_u_proved 5 3 1 1 1 1 hQ hns fund5 one_pos one_pos one_pos hE
  have hpos : 0 < Blind.stepJ 5 3 1 ((1 : ℕ) : ℤ) := by
    rw [stepJ_eq H]
    have := (conjecture1_paper 5 3 1 hQ H.hy H.hu 1 one_pos 1 1 one_pos one_pos (by norm_num)).1
    exact_mod_cast this
  rw [h2] at h1
  push_cast at h1 hpos
  linarith

theorem B3K_2u_false : ¬ Blind.B3K_2u_stmt := by
  intro h
  have hQ : 5 % 4 = 1 := by norm_num
  have hns : ¬ IsSquare 5 := not_isSquare_of_pell 5 3 1 (by norm_num) (by norm_num) (by norm_num)
  have hE : Blind.Eq1 5 1 1 1 := by unfold Blind.Eq1; norm_num
  have H := hyp_of_fund hQ fund5
  have h1 := h 5 3 1 1 1 1 hQ hns fund5 one_pos one_pos one_pos hE
  have h2 := B3K_u_proved 5 3 1 1 1 1 hQ hns fund5 one_pos one_pos one_pos hE
  have hpos : 0 < Blind.stepK 5 3 1 ((1 : ℕ) : ℤ) := by
    rw [stepK_eq H]
    have := (conjecture2_paper 5 3 1 hQ H.hy H.hu 1 one_pos 1 1 one_pos one_pos (by norm_num)).1
    exact_mod_cast this
  rw [h2] at h1
  push_cast at h1 hpos
  linarith

/-! ## B4 -/

section Arrays

variable {c : ℕ} {f : ℕ → ℕ}

/-- If the row-start predicate `P` of Part B is "positive and not `f m` for any `m ≥ 1`", then
the array of Part B (iterate `T = f` from the `g`-th smallest `P`) is `entry` of Part A. -/
lemma arr_generic (G : Good Q u y c f) (P : ℕ → Prop) (T : ℕ → ℕ) (hT : T = f)
    (hP : ∀ w, P w ↔ (0 < w ∧ ∀ m, 0 < m → f m ≠ w)) :
    (fun g h => T^[h] (Nat.nth P g)) = entry Q u y c := by
  have hr : Set.range (seed Q u y c) = {w | P w} := by
    ext w
    show (∃ g, seed Q u y c g = w) ↔ P w
    rw [G.seed_range w]
    exact (hP w).symm
  have hinf : {w | P w}.Infinite := by
    rw [← hr]
    exact Set.infinite_range_of_injective G.seed_strictMono.injective
  have hn : Nat.nth P = seed Q u y c :=
    (StrictMono.range_inj (Nat.nth_strictMono hinf) G.seed_strictMono).mp
      (by rw [Nat.range_nth_of_infinite hinf, hr])
  funext g h
  show T^[h] (Nat.nth P g) = entry Q u y c g h
  rw [G.entry_eq, hT, hn]

lemma inter93 (G : Good Q u y c f) : Blind.IsInterspersion93 (entry Q u y c) := by
  obtain ⟨h1, _, h3, h4, h5⟩ := G.isDispersion
  refine ⟨⟨h1, h4⟩, h3, ?_, fun g g' _ p q a b => h5 g g' p q a b⟩
  intro h a b hab
  show entry Q u y c a h < entry Q u y c b h
  rw [G.entry_eq, G.entry_eq]
  exact (G.mono.iterate h) (G.seed_strictMono hab)

lemma disp93 (G : Good Q u y c f) : Blind.IsDispersion93 (entry Q u y c) := by
  obtain ⟨h1, h2, _, _, _⟩ := G.isDispersion
  refine ⟨h1, h2, f, fun k _ => G.mono (Nat.lt_succ_self k), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [G.entry_eq, G.seed_zero]
    rfl
  · have := G.pos 1 one_pos
    omega
  · ext n
    show (0 < n ∧ ∀ g, entry Q u y c g 0 ≠ n) ↔ ∃ k, 1 ≤ k ∧ f k = n
    constructor
    · rintro ⟨hn, hne⟩
      by_contra hc
      obtain ⟨g, hg⟩ := (G.seed_range n).mpr ⟨hn, fun m hm hfm => hc ⟨m, hm, hfm⟩⟩
      exact hne g hg
    · rintro ⟨k, hk, rfl⟩
      exact ⟨lt_trans hk (G.pos k hk), fun g hg => G.seed_not_image g hk hg.symm⟩
  · intro h _
    rw [G.entry_eq, G.entry_eq, Function.iterate_succ_apply']
  · intro g _ h
    rw [G.entry_eq, G.entry_eq, Function.iterate_succ_apply']

end Arrays

lemma stepJN_eq (H : Hyp Q u y) : Blind.stepJN Q u y = F Q u y 0 := by
  funext n
  unfold Blind.stepJN
  rw [stepJ_eq H, Int.toNat_natCast]
  exact (good H (e := 0) (c := 0) (Or.inl rfl) (by simp)).step_eq n

lemma stepKN_eq (H : Hyp Q u y) : Blind.stepKN Q u y = F Q u y 2 := by
  funext n
  unfold Blind.stepKN
  rw [stepK_eq H, Int.toNat_natCast]
  exact (good H (e := 2) (c := y) (Or.inr rfl) (by ring)).step_eq n

/-- The start predicate of Part B (stated with equation (2)) is "positive and not `F m` for any
`m ≥ 1`", as for `PaperStart` in Part A. -/
lemma startJ_iff (H : Hyp Q u y) (w : ℕ) :
    Blind.IsStartJ Q u y w ↔ (0 < w ∧ ∀ m, 0 < m → F Q u y 0 m ≠ w) := by
  have G := good H (e := 0) (c := 0) (Or.inl rfl) (by simp)
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun m hm hfm => ?_⟩
    have hlt : m < w := hfm ▸ G.pos m hm
    refine hall m 1 hm hlt ?_ (by rw [stepJN_eq H]; exact hfm)
    obtain ⟨j, k, k', hj, hk, hk', e1, e2⟩ := sameJ_iter H hm 1
    simp only [Function.iterate_one] at e2
    rw [hfm] at e2
    lift j to ℕ using hj.le
    lift k to ℕ using hk.le
    lift k' to ℕ using hk'.le
    refine ⟨j, k, k', by exact_mod_cast hj, by exact_mod_cast hk, by exact_mod_cast hk', ?_, ?_⟩
    · unfold Blind.Eq2
      linear_combination e1
    · unfold Blind.Eq2
      linear_combination e2
  · rintro ⟨hw, hni⟩
    refine ⟨hw, fun v m hv hvw _ hit => ?_⟩
    rw [stepJN_eq H] at hit
    rcases m with _ | m
    · simp only [Function.iterate_zero, id_eq] at hit
      omega
    · rw [Function.iterate_succ_apply'] at hit
      exact hni _ (G.iter_pos hv m) hit

lemma startK_iff (H : Hyp Q u y) (w : ℕ) :
    Blind.IsStartK Q u y w ↔ (0 < w ∧ ∀ m, 0 < m → F Q u y 2 m ≠ w) := by
  have G := good H (e := 2) (c := y) (Or.inr rfl) (by ring)
  constructor
  · rintro ⟨hw, hall⟩
    refine ⟨hw, fun m hm hfm => ?_⟩
    have hlt : m < w := hfm ▸ G.pos m hm
    refine hall m 1 hm hlt ?_ (by rw [stepKN_eq H]; exact hfm)
    obtain ⟨k, j, j', hk, hj, hj', e1, e2⟩ := sameK_iter H hm 1
    simp only [Function.iterate_one] at e2
    rw [hfm] at e2
    lift j to ℕ using hj.le
    lift k to ℕ using hk.le
    lift j' to ℕ using hj'.le
    refine ⟨k, j, j', by exact_mod_cast hk, by exact_mod_cast hj, by exact_mod_cast hj', ?_, ?_⟩
    · unfold Blind.Eq1
      linear_combination e1
    · unfold Blind.Eq1
      linear_combination e2
  · rintro ⟨hw, hni⟩
    refine ⟨hw, fun v m hv hvw _ hit => ?_⟩
    rw [stepKN_eq H] at hit
    rcases m with _ | m
    · simp only [Function.iterate_zero, id_eq] at hit
      omega
    · rw [Function.iterate_succ_apply'] at hit
      exact hni _ (G.iter_pos hv m) hit

/-- The fixed-j array of Part B is `entry Q u y 0` of Part A. -/
theorem arrJ_eq (H : Hyp Q u y) : Blind.arrJ Q u y = entry Q u y 0 :=
  arr_generic (good H (e := 0) (c := 0) (Or.inl rfl) (by simp)) (Blind.IsStartJ Q u y)
    (Blind.stepJN Q u y) (stepJN_eq H) (startJ_iff H)

/-- The fixed-k array of Part B is `entry Q u y y` of Part A. -/
theorem arrK_eq (H : Hyp Q u y) : Blind.arrK Q u y = entry Q u y y :=
  arr_generic (good H (e := 2) (c := y) (Or.inr rfl) (by ring)) (Blind.IsStartK Q u y)
    (Blind.stepKN Q u y) (stepKN_eq H) (startK_iff H)

theorem B4J_D_proved : Blind.B4J_D_stmt := by
  intro Q u y hQ _ hF
  have H := hyp_of_fund hQ hF
  rw [arrJ_eq H]
  exact disp93 (good H (e := 0) (c := 0) (Or.inl rfl) (by simp))

theorem B4J_I_proved : Blind.B4J_I_stmt := by
  intro Q u y hQ _ hF
  have H := hyp_of_fund hQ hF
  rw [arrJ_eq H]
  exact inter93 (good H (e := 0) (c := 0) (Or.inl rfl) (by simp))

theorem B4K_D_proved : Blind.B4K_D_stmt := by
  intro Q u y hQ _ hF
  have H := hyp_of_fund hQ hF
  rw [arrK_eq H]
  exact disp93 (good H (e := 2) (c := y) (Or.inr rfl) (by ring))

theorem B4K_I_proved : Blind.B4K_I_stmt := by
  intro Q u y hQ _ hF
  have H := hyp_of_fund hQ hF
  rw [arrK_eq H]
  exact inter93 (good H (e := 2) (c := y) (Or.inr rfl) (by ring))

end BlindCompare

#print axioms BlindCompare.B1_proved
#print axioms BlindCompare.B1s_proved
#print axioms BlindCompare.B2_proved
#print axioms BlindCompare.B2s_proved
#print axioms BlindCompare.B3J_u_proved
#print axioms BlindCompare.B3K_u_proved
#print axioms BlindCompare.B3J_2u_false
#print axioms BlindCompare.B3K_2u_false
#print axioms BlindCompare.arrJ_eq
#print axioms BlindCompare.arrK_eq
#print axioms BlindCompare.B4J_D_proved
#print axioms BlindCompare.B4J_I_proved
#print axioms BlindCompare.B4K_D_proved
#print axioms BlindCompare.B4K_I_proved
