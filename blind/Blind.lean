import Mathlib

/-!
# A second formulation of Section 6 of
Kimberling, "The Equation (j+k+1)^2 - 4k = Q n^2 and Related Dispersions",
J. Integer Sequences 10 (2007), Article 07.2.7.

Formulated from the paper alone (and Kimberling 1993 for (I1)-(I4), (D1)-(D4)), independently of
`Full.lean`.

## Modelling choices

M1. `Q : ℕ`, hypotheses `Q % 4 = 1` and `¬ IsSquare Q` ("positive nonsquare integer
    congruent to 1 mod 4").
M2. "u the least positive integer x such that x^2 - 4 = Q y^2 for some positive integer y":
    `IsFund Q u y` says u is the least element of that set and y is a positive witness for u
    (y is then unique). Theorems quantify over all such (u, y) instead of using a choice
    function. Equation stated in ℤ to avoid truncated subtraction.
M3. Equations (1), (2) are stated in ℤ for natural numbers n j k; positivity of n, j, k
    ("the symbols n, j, k represent positive integers") is a separate hypothesis.
M4. r = (u + y √Q)/2 real; f(n) = Int.fract ((1 + √Q) n / 2); Q₁ = √Q / 2.
    n₁ = ⌊r n⌋ - ⌊y f(n)⌋ is an integer (ℤ) (`stepJ`); fixed-k version adds y (`stepK`).
M5. k₁ (resp. j₁) is the real number given by the displayed two-case formula
    (`kOf`, `jOf`), parity being that of the integer n₁. The printed conclusion
    is stated as an equation in ℝ (B1, B2). Since the paper's j, k are positive integers, a
    stronger form is also stated (B1s, B2s): n₁ > 0 and k₁ is (the cast of) a positive natural
    number.
M6. "Moreover, if n₂ = ..., then the recurrence (21) holds": (21) as printed is
    n₂ = 2u n₁ - n. For Q ≡ 1 mod 4 the trace of r is u, not 2u, so both are stated:
    n₂ = 2u n₁ - n (`B3J_2u`, `B3K_2u`: literal) and n₂ = u n₁ - n (`B3J_u`, `B3K_u`).
    Hypotheses are those of the conjecture (n, j, k positive satisfying (2) resp. (1)).
M7. Arrays (Sections 4-6 construction). S-classes: v, w are in the same class iff they have
    the same j (fixed-j) resp. the same k (fixed-k) in their representations (2) resp. (1)
    (`SameJ`, `SameK`; stated with existential witnesses rather than the closed formulas).
    Inside a class, the paper repeatedly takes "the least number in S not [in a previous
    sequence]" and starts a new sequence w, T w, T² w, ... there (T = stepJ resp. stepK).
    The set of first terms is encoded non-recursively: w is a first term iff w > 0 and w is
    not T^m v for any smaller positive v of the same class (`IsStartJ`, `IsStartK`).
    (By induction this equals "not in the sequence of a smaller first term of the class".)
    "Arrange these sequences so that their first terms form an increasing sequence":
    row g starts at the g-th smallest first term (`Nat.nth`), and row entries are iterates
    of T. Arrays are 0-indexed: `arrJ Q u y g h` is the paper's entry (g+1, h+1).
    T is turned into a map ℕ → ℕ via `Int.toNat`.
M8. Dispersion: Kimberling 1993 (D1)-(D4) literally, array of positive integers, sequence
    s indexed from 1 (`s 0` is unused), strictly increasing on k ≥ 1.
    (D3) "the complement of {b_i1} is the set {s_k}": complement within positive integers.
M9. Interspersion: Kimberling 1993 (I1)-(I4) literally. (I1) "the rows comprise a partition
    of the positive integers": all entries positive and every positive integer occurs at
    exactly one position (g, h).
-/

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

/-! ## The statements as theorems (placeholder proofs). `Compare.lean` proves ten of them and
refutes `B3J_2u` and `B3K_2u`. -/

theorem B1 : B1_stmt := by sorry
theorem B1s : B1s_stmt := by sorry
theorem B2 : B2_stmt := by sorry
theorem B2s : B2s_stmt := by sorry
theorem B3J_2u : B3J_2u_stmt := by sorry
theorem B3J_u : B3J_u_stmt := by sorry
theorem B3K_2u : B3K_2u_stmt := by sorry
theorem B3K_u : B3K_u_stmt := by sorry
theorem B4J_D : B4J_D_stmt := by sorry
theorem B4J_I : B4J_I_stmt := by sorry
theorem B4K_D : B4K_D_stmt := by sorry
theorem B4K_I : B4K_I_stmt := by sorry

end Blind
