import Full

/-! Axioms used by the main theorems of `Full.lean`.

Run: `lake build Full && lake env lean Axioms.lean`.
Expected on every line: `[propext, Classical.choice, Quot.sound]`
(the three standard axioms of Lean with classical logic; nothing else). -/

#print axioms KimberlingDispersion.kimberling_general
#print axioms KimberlingDispersion.kimberling_Q13
#print axioms KimberlingDispersion.theorem2
#print axioms KimberlingDispersion.conjecture1_paper
#print axioms KimberlingDispersion.conjecture2_paper
#print axioms KimberlingDispersion.recurrence
#print axioms KimberlingDispersion.dispersion
#print axioms KimberlingDispersion.dispersion_K93
#print axioms KimberlingDispersion.rows_fixed
#print axioms KimberlingDispersion.paper_arrays
#print axioms KimberlingDispersion.step_floor
#print axioms KimberlingDispersion.leastU_spec
#print axioms KimberlingDispersion.exists_pell
