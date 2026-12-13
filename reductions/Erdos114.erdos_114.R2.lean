import FormalConjectures.ErdosProblems.«114»

/-!
# Degree-1 Translation-Isometry Discharge and Degree-2 vs. Degree-≥3 Split for `Erdos114.erdos_114`

Unconditionally proves the degree-1 case `n = 1` of the Erdős–Herzog–Piranian lemniscate length
conjecture via translation invariance of 1-dimensional Hausdorff measure (`Isometry.hausdorffMeasure_image`),
and splits `2 ≤ n` into:
- `H1`: quadratic monic polynomials (`n = 2`, Eremenko–Hayman),
- `H2`: degree `3 ≤ n` monic polynomials.
-/

open Polynomial MeasureTheory Erdos114

namespace OMA.R_Erdos114_erdos_114_R2

private lemma lemniscateLength_deg_one (p : ℂ[X]) (hp : p.Monic) (hdeg : p.natDegree = 1) :
    lemniscateLength p = lemniscateLength (X ^ 1 - 1) := by
  have hp_eq : p = C (p.coeff 1) * X + C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg)
  have hc1 : p.coeff 1 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, hp.leadingCoeff]
  have heval : ∀ z : ℂ, p.eval z = z + p.coeff 0 := fun z => by
    rw [hp_eq, hc1]
    simp
  let f : ℂ → ℂ := fun w => w - (1 + p.coeff 0)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b => by
    simp only [f, dist_eq_norm]
    congr 1
    ring
  have himg : lemniscate p = f '' lemniscate (X ^ 1 - 1) := by
    ext z
    simp only [lemniscate, Set.mem_ofPred_eq, Set.mem_image, f, pow_one,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, heval]
    constructor
    · intro hz
      refine ⟨z + (1 + p.coeff 0), ?_, by ring⟩
      have heq : z + (1 + p.coeff 0) - 1 = z + p.coeff 0 := by ring
      rw [heq]
      exact hz
    · rintro ⟨w, hw, rfl⟩
      have heq : w - (1 + p.coeff 0) + p.coeff 0 = w - 1 := by ring
      rw [heq]
      exact hw
  rw [lemniscateLength, lemniscateLength, himg,
    hf_iso.hausdorffMeasure_image (Or.inl (by norm_num))]

/-- Quadratic case (`n = 2`) of the Erdős–Herzog–Piranian lemniscate length conjecture. -/
def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 2 →
    lemniscateLength p ≤ lemniscateLength (X ^ 2 - 1)

/-- Higher-degree case (`3 ≤ n`) of the Erdős–Herzog–Piranian lemniscate length conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    lemniscateLength p ≤ lemniscateLength (X ^ n - 1)

theorem main : H1 → H2 → type_of% @Erdos114.erdos_114 := by
  intro h1 h2 n hn p hp hdeg
  by_cases hn1 : n = 1
  · subst hn1
    exact le_of_eq (lemniscateLength_deg_one p hp hdeg)
  · by_cases hn2 : n = 2
    · subst hn2
      exact h1 p hp hdeg
    · exact h2 n (by omega) p hp hdeg

end OMA.R_Erdos114_erdos_114_R2
