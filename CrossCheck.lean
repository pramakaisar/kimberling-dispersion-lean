import Mathlib

/-!
# Kimberling's dispersion conjectures for `Q ≡ 1 (mod 4)`

Source: C. Kimberling, "The Equation (j+k+1)^2 - 4k = Q n^2 and Related Dispersions",
Journal of Integer Sequences 10 (2007), Article 07.2.7, Section 6 (Conjectures 1 and 2 and the
unnumbered conjecture that the fixed-j and fixed-k arrays are dispersions). OEIS A120862 and A120863
are the case `Q = 13`.

Setting: `Q ≡ 1 (mod 4)`, and `u, y` positive integers with `u^2 - 4 = Q y^2` (the paper takes the
least such `u`; here any solution is allowed). Put `r = (u + y √Q)/2` and `ω = (1 + √Q)/2`.

* fixed-j step (Conjecture 1): `n ↦ ⌊r n⌋ - ⌊y · fract(ω n)⌋`
* fixed-k step (Conjecture 2): `n ↦ ⌊r n⌋ - ⌊y · fract(ω n)⌋ + y`

The paper's recurrence (21) is printed as `n₂ = 2u n₁ - n`; for `Q ≡ 1 (mod 4)` the correct
coefficient is `u` (as used in the OEIS entries: `11` for `Q = 13`), and that is what is stated here.
-/

namespace KimberlingDispersion

/-- `⌊r n⌋ - ⌊y · fract(ω n)⌋ + c`. `c = 0`: fixed-j step. `c = y`: fixed-k step. -/
noncomputable def step (Q u y c n : ℕ) : ℕ :=
  (⌊(((u : ℝ) + (y : ℝ) * Real.sqrt (Q : ℝ)) / 2) * (n : ℝ)⌋ -
    ⌊(y : ℝ) * Int.fract (((1 + Real.sqrt (Q : ℝ)) / 2) * (n : ℝ))⌋).toNat + c

/-- A row of the array: seed, its step, then `x_h = u x_{h-1} - x_{h-2}`. -/
noncomputable def row (Q u y c seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | 1 => step Q u y c seed
  | h + 2 => u * row Q u y c seed (h + 1) - row Q u y c seed h

/-- The first positive integer unused by any earlier row. -/
noncomputable def seed (Q u y c : ℕ) (g : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ r : ℕ, r < g → ∀ h : ℕ, row Q u y c (seed Q u y c r) h ≠ n}
termination_by g
decreasing_by omega

noncomputable def entry (Q u y c g h : ℕ) : ℕ := row Q u y c (seed Q u y c g) h

/-- Kimberling's notion of a dispersion (equivalently interspersion), zero-based indices:
positive entries, increasing first column, increasing rows, every positive integer exactly once,
and the interspersion property. -/
def IsDispersion (D : ℕ → ℕ → ℕ) : Prop :=
  (∀ g h : ℕ, 0 < D g h) ∧
  StrictMono (fun g => D g 0) ∧
  (∀ g : ℕ, StrictMono (D g)) ∧
  (∀ n : ℕ, 0 < n → ∃! gh : ℕ × ℕ, D gh.1 gh.2 = n) ∧
  (∀ g r i h : ℕ, D g i < D r h → D r h < D g (i + 1) →
    D g (i + 1) < D r (h + 1) ∧ D r (h + 1) < D g (i + 2))

/-! ## Helper development -/

section Helpers

variable {Q u y : ℕ}

/-- The standing hypotheses. -/
structure Hyp (Q u y : ℕ) : Prop where
  hQ : Q % 4 = 1
  hy : 0 < y
  hu : u ^ 2 = Q * y ^ 2 + 4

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

lemma Hyp.lt (H : Hyp Q u y) : y + 2 ≤ u := by
  have h1 := H.par
  have h2 := H.hu'
  have hQp := H.Qpos
  by_contra hcon
  have h3 : u ≤ y := by omega
  have h4 := Nat.mul_le_mul h3 h3
  have h5 : y * y ≤ Q * (y * y) := Nat.le_mul_of_pos_left _ hQp
  omega

lemma Hyp.dec (H : Hyp Q u y) : ∃ a b, u = y + 2 * a ∧ 1 ≤ a ∧ Q = 4 * b + 1 := by
  have h1 := H.par
  have h2 := H.lt
  have h3 := H.hQ
  exact ⟨(u - y) / 2, Q / 4, by omega, by omega, by omega⟩

/-- `Q n²` is never a perfect square. -/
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

/-- Largest integer below `sqrt Q * n` with the parity of `n`. -/
def s (Q n : ℕ) : ℕ :=
  if (Nat.sqrt (Q * n * n) + n) % 2 = 0 then Nat.sqrt (Q * n * n)
  else Nat.sqrt (Q * n * n) - 1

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

/-- The step map: `e = 0` is the fixed-j step, `e = 2` the fixed-k step. -/
def F (Q u y e n : ℕ) : ℕ := (u * n + y * s Q n + y * e) / 2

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

lemma F_pos (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) : n < F Q u y e n := by
  have h1 := two_F H he hn
  have h2 := H.lt
  have h3 := Nat.mul_le_mul_right n (show 3 ≤ u by have := H.hy; omega)
  omega

lemma F_iter_pos (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) (h : ℕ) :
    0 < (F Q u y e)^[h] n := by
  induction h with
  | zero => simpa using hn
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact lt_trans ih (F_pos H he ih)

lemma int_key (Q U Y N T F T1 : ℤ) (hU : U ^ 2 = Q * Y ^ 2 + 4) (hF : 2 * F = U * N + Y * T)
    (ht : 2 * T1 = U * T + Q * Y * N) : Q * F ^ 2 - T1 ^ 2 = Q * N ^ 2 - T ^ 2 := by
  have : 4 * (Q * F ^ 2 - T1 ^ 2) = 4 * (Q * N ^ 2 - T ^ 2) := by
    linear_combination (Q * (2 * F + (U * N + Y * T))) * hF
      - (2 * T1 + (U * T + Q * Y * N)) * ht + (Q * N ^ 2 - T ^ 2) * hU
  linarith

lemma int_core (Q U Y N S E F t : ℤ) (hU : U ^ 2 = Q * Y ^ 2 + 4) (hE : E = 0 ∨ E = 2)
    (hF : 2 * F = U * N + Y * (S + E)) (ht : 2 * (t + E) = U * (S + E) + Q * Y * N)
    (h1 : S * S < Q * N * N) (h2 : Q * N * N < (S + 2) * (S + 2)) (hge : S ≤ t) :
    t * t < Q * F * F ∧ Q * F * F < (t + 2) * (t + 2) := by
  have key := int_key Q U Y N (S + E) F (t + E) hU hF ht
  rcases hE with rfl | rfl
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- The unit acts on the "square-root part". -/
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

/-- The invariant (`4 j` for `e = 0`, `-4 k` for `e = 2`) is preserved by the step. -/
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

lemma D_iter (H : Hyp Q u y) {e n : ℕ} (he : e = 0 ∨ e = 2) (hn : 0 < n) (h : ℕ) :
    (Q : ℤ) * ((F Q u y e)^[h] n : ℤ) ^ 2 - ((s Q ((F Q u y e)^[h] n) : ℤ) + e) ^ 2
      = (Q : ℤ) * (n : ℤ) ^ 2 - ((s Q n : ℤ) + e) ^ 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', D_F H he (F_iter_pos H he hn h), ih]

/-- The recurrence `n₂ = u n₁ - n`. -/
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

/-- The real floor formula is the integer step map. -/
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

/-- Abstract properties of a step map sufficient for the dispersion argument. -/
structure Good (Q u y c : ℕ) (f : ℕ → ℕ) : Prop where
  step_eq : ∀ n, step Q u y c n = f n
  pos : ∀ n, 0 < n → n < f n
  gap : ∀ n, f n + 2 ≤ f (n + 1)
  recur : ∀ n, 0 < n → f (f n) + n = u * f n

lemma good (H : Hyp Q u y) {e c : ℕ} (he : e = 0 ∨ e = 2) (hc : 2 * c = y * e) :
    Good Q u y c (F Q u y e) where
  step_eq := step_eq H he hc
  pos := fun _ hn ↦ F_pos H he hn
  gap := F_gap H he
  recur := fun _ hn ↦ F_F H he hn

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

lemma mono (G : Good Q u y c f) : StrictMono f :=
  strictMono_nat_of_lt_succ (fun n ↦ by have := G.gap n; omega)

lemma iter_pos (G : Good Q u y c f) {n : ℕ} (hn : 0 < n) (h : ℕ) : 0 < f^[h] n := by
  induction h with
  | zero => simpa using hn
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact lt_trans ih (G.pos _ ih)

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

lemma not_image (G : Good Q u y c f) (B : ℕ) : ∀ m, f m ≠ f B + 1 := by
  intro m hm
  rcases Nat.lt_or_ge B m with h | h
  · have h1 := G.mono.monotone (Nat.succ_le_of_lt h)
    have h2 := G.gap B
    simp only [Nat.succ_eq_add_one] at h1
    omega
  · have h1 := G.mono.monotone h
    omega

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

lemma seed_pos (G : Good Q u y c f) : ∀ g, 0 < seed Q u y c g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    have hd := G.seed_def' g ih
    have hm := Nat.sInf_mem (G.U_nonempty (seed Q u y c) g)
    rw [← hd] at hm
    exact hm.1

lemma seed_def (G : Good Q u y c f) (g : ℕ) :
    seed Q u y c g =
      sInf {n : ℕ | 0 < n ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ n} :=
  G.seed_def' g (fun r _ ↦ G.seed_pos r)

lemma seed_mem (G : Good Q u y c f) (g : ℕ) :
    0 < seed Q u y c g ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ seed Q u y c g := by
  have hm := Nat.sInf_mem (G.U_nonempty (seed Q u y c) g)
  rw [← G.seed_def g] at hm
  exact hm

lemma seed_le (G : Good Q u y c f) {g n : ℕ} (hn : 0 < n)
    (h : ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed Q u y c r) ≠ n) : seed Q u y c g ≤ n := by
  rw [G.seed_def]
  exact Nat.sInf_le ⟨hn, h⟩

lemma seed_strictMono (G : Good Q u y c f) : StrictMono (seed Q u y c) := by
  apply strictMono_nat_of_lt_succ
  intro g
  obtain ⟨h0, h1⟩ := G.seed_mem (g + 1)
  have h2 : seed Q u y c g ≤ seed Q u y c (g + 1) :=
    G.seed_le h0 (fun r hr h ↦ h1 r (Nat.lt_succ_of_lt hr) h)
  have h3 := h1 g (Nat.lt_succ_self g) 0
  simp only [Function.iterate_zero, id_eq] at h3
  omega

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

lemma entry_eq (G : Good Q u y c f) (g h : ℕ) :
    entry Q u y c g h = f^[h] (seed Q u y c g) :=
  (G.row_eq (G.seed_pos g) h).1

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

/-- `(Q n² - s²)/4` is a positive integer at most `s`. -/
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

/-- Any positive representation is the canonical one. -/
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

lemma mk_k (H : Hyp Q u y) {n1 : ℕ} (hn1 : 0 < n1) (j : ℤ)
    (h4 : 4 * j = (Q : ℤ) * (n1 : ℤ) ^ 2 - (s Q n1 : ℤ) ^ 2) :
    ∃ k1 : ℤ, 0 < k1 ∧ (j + k1 + 1) ^ 2 - 4 * k1 = (Q : ℤ) * (n1 : ℤ) ^ 2 := by
  obtain ⟨-, -, h2⟩ := H.s_spec hn1
  have h2z : (Q : ℤ) * n1 * n1 < (s Q n1 + 2) * (s Q n1 + 2) := by exact_mod_cast h2
  exact ⟨s Q n1 + 1 - j, by nlinarith, by linear_combination h4⟩

lemma mk_j (H : Hyp Q u y) {n1 : ℕ} (hn1 : 0 < n1) (k : ℤ)
    (h4 : 4 * k = ((s Q n1 : ℤ) + 2) ^ 2 - (Q : ℤ) * (n1 : ℤ) ^ 2) :
    ∃ j1 : ℤ, 0 < j1 ∧ (j1 + k + 1) ^ 2 - 4 * k = (Q : ℤ) * (n1 : ℤ) ^ 2 := by
  obtain ⟨-, h1, -⟩ := H.s_spec hn1
  have h1z : (s Q n1 : ℤ) * s Q n1 < Q * n1 * n1 := by exact_mod_cast h1
  exact ⟨s Q n1 + 1 - k, by nlinarith, by linear_combination (-1 : ℤ) * h4⟩

end Helpers


/-- Every `n > 0` has exactly one representation with positive `j, k` (Kimberling, Theorem 1). -/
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

/-- Conjecture 1: the fixed-j step keeps `j`. -/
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

/-- Conjecture 2: the fixed-k step keeps `k`. -/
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

/-- The corrected recurrence (21) for both steps: `n₂ = u n₁ - n`. -/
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

/-- The fixed-j and fixed-k arrays are dispersions. -/
theorem dispersion (Q u y : ℕ) (hQ : Q % 4 = 1) (hy : 0 < y) (hu : u ^ 2 = Q * y ^ 2 + 4) :
    IsDispersion (entry Q u y 0) ∧ IsDispersion (entry Q u y y) := by
  have H : Hyp Q u y := ⟨hQ, hy, hu⟩
  exact ⟨(good H (e := 0) (c := 0) (Or.inl rfl) (by simp)).isDispersion,
    (good H (e := 2) (c := y) (Or.inr rfl) (by ring)).isDispersion⟩

/-- Each row of the fixed-j array has a common `j`; each row of the fixed-k array a common `k`. -/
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

#print axioms KimberlingDispersion.repr_unique
#print axioms KimberlingDispersion.conjecture1
#print axioms KimberlingDispersion.conjecture2
#print axioms KimberlingDispersion.recurrence
#print axioms KimberlingDispersion.dispersion
#print axioms KimberlingDispersion.rows_fixed

/-!
# OEIS A120862: The fixed-j dispersion for Q = 13

https://oeis.org/A120862 gives the fixed-j array, using the row step in
Conjecture 1 of Kimberling's "The Equation (j+k+1)²-4k=Qn² and Related
Dispersions" (2007). Section 6 conjectures that the resulting array
is a dispersion.
-/

namespace OMA.S_oeis_a120862

noncomputable def secondTerm (n : ℕ) : ℕ :=
  (⌊((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ)⌋ -
    ⌊3 * Int.fract (((1 + Real.sqrt 13) / 2) * (n : ℝ))⌋).toNat

/-- Zero-based column index, with the row starting at its seed. -/
noncomputable def row (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | 1 => secondTerm seed
  | h + 2 => 11 * row seed (h + 1) - row seed h

/-- The first positive integer unused by any earlier row. -/
noncomputable def seed (g : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ r : ℕ, r < g → ∀ h : ℕ, row (seed r) h ≠ n}
termination_by g
decreasing_by omega

noncomputable def entry (g h : ℕ) : ℕ := row (seed g) h

-- BRIDGE-BEGIN
/-! Bridging lemmas (cross-check): the site definitions of A120862 coincide with the general
`KimberlingDispersion` definitions at `Q = 13, u = 11, y = 3, c = 0`. -/

lemma secondTerm_eq (n : ℕ) : secondTerm n = KimberlingDispersion.step 13 11 3 0 n := by
  simp only [secondTerm, KimberlingDispersion.step, Nat.cast_ofNat, add_zero]

lemma row_eq (s : ℕ) : ∀ h, row s h = KimberlingDispersion.row 13 11 3 0 s h ∧
    row s (h + 1) = KimberlingDispersion.row 13 11 3 0 s (h + 1) := by
  intro h
  induction h with
  | zero =>
    exact ⟨by simp [row, KimberlingDispersion.row],
      by simp [row, KimberlingDispersion.row, secondTerm_eq]⟩
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    show row s (h + 2) = KimberlingDispersion.row 13 11 3 0 s (h + 2)
    rw [row, KimberlingDispersion.row, ih.1, ih.2]

lemma seed_eq : ∀ g, seed g = KimberlingDispersion.seed 13 11 3 0 g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rw [seed.eq_1 g, KimberlingDispersion.seed.eq_1 13 11 3 0 g]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun r hr h ↦ ?_⟩
      rw [← ih r hr, ← (row_eq _ h).1]
      exact h1 r hr h
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun r hr h ↦ ?_⟩
      rw [ih r hr, (row_eq _ h).1]
      exact h1 r hr h

lemma entry_eq (g h : ℕ) : entry g h = KimberlingDispersion.entry 13 11 3 0 g h := by
  unfold entry KimberlingDispersion.entry
  rw [seed_eq, (row_eq _ h).1]

lemma entry_fun_eq : entry = KimberlingDispersion.entry 13 11 3 0 := by
  funext g h
  exact entry_eq g h

-- BRIDGE-END
theorem main :
    (∀ g h : ℕ, 0 < entry g h) ∧
    StrictMono (fun g => entry g 0) ∧
    (∀ g : ℕ, StrictMono (entry g)) ∧
    (∀ n : ℕ, 0 < n → ∃! gh : ℕ × ℕ, entry gh.1 gh.2 = n) ∧
    (∀ g r i h : ℕ, entry g i < entry r h → entry r h < entry g (i + 1) →
      entry g (i + 1) < entry r (h + 1) ∧ entry r (h + 1) < entry g (i + 2)) ∧
    (∀ g : ℕ, ∃ j : ℤ, 0 < j ∧
      ∀ h : ℕ, ∃ k : ℤ, 0 < k ∧
        (j + k + 1) ^ 2 - 4 * k = 13 * (entry g h : ℤ) ^ 2) := by
-- PROOF-BEGIN
  -- The two general theorems used, specialised to Q = 13, u = 11, y = 3 (fixed-j half, c = 0).
  have hd := (KimberlingDispersion.dispersion 13 11 3 (by norm_num) (by norm_num) (by norm_num)).1
  have hr := (KimberlingDispersion.rows_fixed 13 11 3 (by norm_num) (by norm_num) (by norm_num)).1
  rw [← entry_fun_eq] at hd
  unfold KimberlingDispersion.IsDispersion at hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro g
  obtain ⟨j, hj, hh⟩ := hr g
  refine ⟨j, hj, fun h ↦ ?_⟩
  obtain ⟨k, hk, e⟩ := hh h
  exact ⟨k, hk, by rw [e, entry_eq]; norm_num⟩
-- PROOF-END

end OMA.S_oeis_a120862

/-!
# A120863: The fixed-k dispersion for Q = 13

Source: https://oeis.org/A120863
Credit: @harryxo

Let α = (1 + √13)/2 and r = (11 + 3√13)/2. The array starts its first row at 1
and each subsequent row at the least positive integer absent from earlier rows.
If a row starts at n, its second term is floor(r*n) - floor(3*frac(α*n)) + 3.
Subsequent terms satisfy the recurrence x(h+2) = 11*x(h+1) - x(h).

Every positive integer occurs exactly once and the rows are mutually interspersed.
In each row the positive integer k in (j+k+1)² - 4*k = 13*n² stays fixed as n
runs through the row and j ranges over positive integers.

Formalization notes
* Row and column indices are positive and follow the OEIS convention. The value at
  column 0 is unused. Reading by ascending antidiagonals is the serialization
  of the array, while the claims are about its entries.
* The printed floor expression is evaluated in ℤ and converted to ℕ. It is
  positive on the domain. The row recurrence uses natural subtraction, with no
  truncation since 11*x(h+1) is at least x(h).
* The least-unused rule is expressed via the infimum of the corresponding set
  of naturals. IsLeast asserts that the set contains the selected number.
* For each earlier and later row, interspersion means consecutive entries of
  the earlier row bracket the first and all subsequent entries of the later row.
* The final conjunct asserts the fixed-k property using positive integer witnesses
  to the Diophantine equation. Several different rows can use the same k.
-/

namespace OMA.S_oeis_a120863

noncomputable def alpha : ℝ := (1 + Real.sqrt 13) / 2

noncomputable def f (n : ℕ) : ℕ :=
  (⌊((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ)⌋ -
    ⌊3 * Int.fract (alpha * (n : ℝ))⌋ + 3).toNat

noncomputable def row (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => n
  | 2 => f n
  | h + 3 => 11 * row n (h + 2) - row n (h + 1)

noncomputable def rowStart (g : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ r : ℕ, 1 ≤ r → r < g → ∀ h : ℕ, 1 ≤ h → row (rowStart r) h ≠ n}
termination_by g
decreasing_by omega

noncomputable def D (g h : ℕ) : ℕ := row (rowStart g) h

-- BRIDGE-BEGIN
/-! Bridging lemmas (cross-check): the site definitions of A120863 coincide, after the index shift
`D (g+1) (h+1) = entry g h`, with the general `KimberlingDispersion` definitions at
`Q = 13, u = 11, y = 3, c = 3`; plus index-free consequences of `IsDispersion`. -/

/-- `(x + 3).toNat` versus `x.toNat + 3`: the bracket is nonnegative. -/
lemma f_eq (n : ℕ) : f n = KimberlingDispersion.step 13 11 3 3 n := by
  have key : ⌊3 * Int.fract (alpha * (n : ℝ))⌋ ≤ ⌊((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ)⌋ := by
    refine Int.floor_mono ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : Int.fract (alpha * (n : ℝ)) < 1 := Int.fract_lt_one _
      have h2 : (0 : ℝ) ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h4 : (0 : ℝ) ≤ Real.sqrt 13 * n := by positivity
      nlinarith [h4]
  have e : KimberlingDispersion.step 13 11 3 3 n =
      (⌊((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ)⌋ -
        ⌊3 * Int.fract (alpha * (n : ℝ))⌋).toNat + 3 := by
    simp only [KimberlingDispersion.step, alpha, Nat.cast_ofNat]
  rw [e]
  unfold f
  omega

lemma row_eq (s : ℕ) : ∀ h, row s (h + 1) = KimberlingDispersion.row 13 11 3 3 s h ∧
    row s (h + 2) = KimberlingDispersion.row 13 11 3 3 s (h + 1) := by
  intro h
  induction h with
  | zero =>
    exact ⟨by simp [row, KimberlingDispersion.row],
      by simp [row, KimberlingDispersion.row, f_eq]⟩
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    show row s (h + 3) = KimberlingDispersion.row 13 11 3 3 s (h + 2)
    rw [row, KimberlingDispersion.row, ih.1, ih.2]

lemma row_succ (s h : ℕ) : row s (h + 1) = KimberlingDispersion.row 13 11 3 3 s h :=
  (row_eq s h).1

lemma rowStart_eq : ∀ g, rowStart (g + 1) = KimberlingDispersion.seed 13 11 3 3 g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rw [rowStart.eq_1 (g + 1), KimberlingDispersion.seed.eq_1 13 11 3 3 g]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun r hr h ↦ ?_⟩
      rw [← ih r hr, ← row_succ]
      exact h1 (r + 1) (by omega) (by omega) (h + 1) (by omega)
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun r hr1 hr h hh ↦ ?_⟩
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      rw [ih r' (by omega), row_succ]
      exact h1 r' (by omega) h'

lemma D_eq (g h : ℕ) : D (g + 1) (h + 1) = KimberlingDispersion.entry 13 11 3 3 g h := by
  unfold D KimberlingDispersion.entry
  rw [rowStart_eq, row_succ]

/-- In a dispersion, equal entries have equal positions. -/
lemma disp_inj {E : ℕ → ℕ → ℕ} (hE : KimberlingDispersion.IsDispersion E) {a b c d : ℕ}
    (e : E a b = E c d) : a = c ∧ b = d := by
  obtain ⟨hpos, -, -, huniq, -⟩ := hE
  obtain ⟨p, -, hp⟩ := huniq (E c d) (hpos c d)
  have e1 := hp (a, b) e
  have e2 := hp (c, d) rfl
  exact Prod.mk.inj (e1.trans e2.symm)

/-- In a dispersion, the top-left entry is `1`. -/
lemma disp_first {E : ℕ → ℕ → ℕ} (hE : KimberlingDispersion.IsDispersion E) : E 0 0 = 1 := by
  obtain ⟨hpos, hcol, hrow, huniq, -⟩ := hE
  obtain ⟨⟨a, b⟩, hab, -⟩ := huniq 1 (by norm_num)
  dsimp only at hab
  have h1 : E a 0 ≤ E a b := (hrow a).monotone (Nat.zero_le b)
  have h2 : E 0 0 ≤ E a 0 := hcol.monotone (Nat.zero_le a)
  have h3 := hpos 0 0
  omega

/-- In a dispersion, each row starts at the least positive integer absent from earlier rows. -/
lemma disp_least {E : ℕ → ℕ → ℕ} (hE : KimberlingDispersion.IsDispersion E) (g : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, E r h ≠ n} (E g 0) := by
  have hE2 := hE
  obtain ⟨hpos, hcol, hrow, huniq, -⟩ := hE2
  constructor
  · refine ⟨hpos g 0, fun r hr h e ↦ ?_⟩
    have := (disp_inj hE e).1
    omega
  · rintro n ⟨hn, hne⟩
    obtain ⟨⟨a, b⟩, hab, -⟩ := huniq n hn
    dsimp only at hab
    have ha : g ≤ a := by
      by_contra hc
      exact hne a (by omega) b hab
    have h1 : E a 0 ≤ E a b := (hrow a).monotone (Nat.zero_le b)
    have h2 : E g 0 ≤ E a 0 := hcol.monotone ha
    omega

/-- In a dispersion, a later row is bracketed, term by term, by consecutive entries of an
earlier row. -/
lemma disp_inter {E : ℕ → ℕ → ℕ} (hE : KimberlingDispersion.IsDispersion E) {g r : ℕ}
    (hgr : g < r) : ∃ i, ∀ t, E g (i + t) < E r t ∧ E r t < E g (i + t + 1) := by
  have hE2 := hE
  obtain ⟨hpos, hcol, hrow, huniq, hint⟩ := hE2
  have hlt : E g 0 < E r 0 := hcol hgr
  have hex : ∃ i, E r 0 < E g (i + 1) := by
    refine ⟨E r 0, ?_⟩
    have : E r 0 + 1 ≤ E g (E r 0 + 1) := (hrow g).id_le (E r 0 + 1)
    omega
  obtain ⟨i, hs, hm⟩ : ∃ i, E r 0 < E g (i + 1) ∧ ∀ m, m < i → ¬ E r 0 < E g (m + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  have hlo : E g i < E r 0 := by
    rcases i with _ | i'
    · exact hlt
    · have h1 : ¬ E r 0 < E g (i' + 1) := hm i' (Nat.lt_succ_self i')
      have h2 : E g (i' + 1) ≠ E r 0 := fun e ↦ by
        have := (disp_inj hE e).1
        omega
      omega
  refine ⟨i, fun t ↦ ?_⟩
  induction t with
  | zero => exact ⟨hlo, hs⟩
  | succ t ih =>
    have h := hint g r (i + t) t ih.1 ih.2
    rw [show i + (t + 1) = i + t + 1 by omega]
    exact h

-- BRIDGE-END
theorem main :
    D 1 1 = 1 ∧
    (∀ g : ℕ, 1 ≤ g → IsLeast
      {n : ℕ | 0 < n ∧ ∀ r : ℕ, 1 ≤ r → r < g → ∀ h : ℕ, 1 ≤ h → D r h ≠ n}
      (D g 1)) ∧
    (∀ n : ℕ, 0 < n → ∃! gh : ℕ × ℕ, 1 ≤ gh.1 ∧ 1 ≤ gh.2 ∧ D gh.1 gh.2 = n) ∧
    (∀ g r : ℕ, 1 ≤ g → g < r → ∃ h : ℕ, 1 ≤ h ∧
      ∀ t : ℕ, D g (h + t) < D r (1 + t) ∧ D r (1 + t) < D g (h + t + 1)) ∧
    (∀ g : ℕ, 1 ≤ g → ∃ k : ℤ, 0 < k ∧
      ∀ h : ℕ, 1 ≤ h → ∃ j : ℤ, 0 < j ∧
        (j + k + 1) ^ 2 - 4 * k = 13 * (D g h : ℤ) ^ 2) := by
-- PROOF-BEGIN
  -- The two general theorems used, specialised to Q = 13, u = 11, y = 3 (fixed-k half, c = y = 3).
  have hd := (KimberlingDispersion.dispersion 13 11 3 (by norm_num) (by norm_num) (by norm_num)).2
  have hr := (KimberlingDispersion.rows_fixed 13 11 3 (by norm_num) (by norm_num) (by norm_num)).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (D_eq 0 0).trans (disp_first hd)
  · intro g hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hset : {n : ℕ | 0 < n ∧ ∀ r : ℕ, 1 ≤ r → r < g' + 1 → ∀ h : ℕ, 1 ≤ h → D r h ≠ n}
        = {n : ℕ | 0 < n ∧
            ∀ r : ℕ, r < g' → ∀ h : ℕ, KimberlingDispersion.entry 13 11 3 3 r h ≠ n} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, fun r hr h ↦ ?_⟩
        rw [← D_eq]
        exact h1 (r + 1) (by omega) (by omega) (h + 1) (by omega)
      · rintro ⟨h0, h1⟩
        refine ⟨h0, fun r hr1 hr h hh ↦ ?_⟩
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
        rw [D_eq]
        exact h1 r' (by omega) h'
    rw [hset, show D (g' + 1) 1 = KimberlingDispersion.entry 13 11 3 3 g' 0 from D_eq g' 0]
    exact disp_least hd g'
  · intro n hn
    obtain ⟨-, -, -, huniq, -⟩ := hd
    obtain ⟨⟨a, b⟩, hab, hu⟩ := huniq n hn
    dsimp only at hab
    refine ⟨(a + 1, b + 1), ⟨Nat.le_add_left 1 a, Nat.le_add_left 1 b, (D_eq a b).trans hab⟩, ?_⟩
    rintro ⟨g, h⟩ ⟨hg, hh, e⟩
    dsimp only at hg hh e
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    rw [D_eq] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (g', h') e)
    rfl
  · intro g r hg hgr
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨i, hi⟩ := disp_inter hd (show g' < r' by omega)
    refine ⟨i + 1, by omega, fun t ↦ ?_⟩
    have e1 : D (g' + 1) (i + 1 + t) = KimberlingDispersion.entry 13 11 3 3 g' (i + t) := by
      rw [show i + 1 + t = (i + t) + 1 by omega, D_eq]
    have e2 : D (r' + 1) (1 + t) = KimberlingDispersion.entry 13 11 3 3 r' t := by
      rw [show 1 + t = t + 1 by omega, D_eq]
    have e3 : D (g' + 1) (i + 1 + t + 1) =
        KimberlingDispersion.entry 13 11 3 3 g' (i + t + 1) := by
      rw [show i + 1 + t + 1 = (i + t + 1) + 1 by omega, D_eq]
    rw [e1, e2, e3]
    exact hi t
  · intro g hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨k, hk, hh⟩ := hr g'
    refine ⟨k, hk, fun h hh1 ↦ ?_⟩
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    obtain ⟨j, hj, e⟩ := hh h'
    exact ⟨j, hj, by rw [e, D_eq]; norm_num⟩
-- PROOF-END

end OMA.S_oeis_a120863
