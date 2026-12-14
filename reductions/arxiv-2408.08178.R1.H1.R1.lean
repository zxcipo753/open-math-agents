import OMAReductions.R_arxiv_2408_08178_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational specialization of logarithm matrices

Evaluate every entry by the same rational linear functional. These
specializations form a matrix space over the rationals. A single
coefficient vanishing on the entire space lifts back to the original
matrix by separation with the algebraic dual.
-/

namespace OMA.R_arxiv_2408_08178_R1_H1_R1

/-- Transfer of the determinantal relation under rational specialization.
Only the restriction of the functional to the span of the entries matters. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    (∀ i j, IsAlgebraic ℚ (Complex.exp (M i j))) → M.det = 0 →
    ∀ f : Module.Dual ℚ ℂ, (M.map f).det = 0

/-- A singular rational matrix space has a common vanishing coefficient.
One route is to study the kernel and image of a member of maximal rank. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ)),
    (∀ A ∈ S, A.det = 0) →
    ∃ w v : Fin n → ℚ, w ≠ 0 ∧ v ≠ 0 ∧
      ∀ A ∈ S, (∑ i, ∑ j, w i * A i j * v j) = 0

theorem main : H1 → H2 → OMA.R_arxiv_2408_08178_R1.H1 := by
  intro transfer singular n M hlog hdet
  let specialize : Module.Dual ℚ ℂ →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
    { toFun := fun f => M.map f
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  have hs : ∀ A ∈ LinearMap.range specialize, A.det = 0 := by
    rintro _ ⟨f, rfl⟩
    exact transfer n M hlog hdet f
  obtain ⟨w, v, hw, hv, h⟩ := singular n _ hs
  refine ⟨w, v, hw, hv, (Module.forall_dual_apply_eq_zero_iff ℚ _).mp ?_⟩
  intro f
  rw [← h (specialize f) ⟨f, rfl⟩, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = w i * f (M i j) * v j
  rw [mul_comm _ (algebraMap ℚ ℂ (v j)), ← Algebra.smul_def, ← Algebra.smul_def,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end OMA.R_arxiv_2408_08178_R1_H1_R1
