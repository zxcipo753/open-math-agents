import OMAStatements.S_arxiv_1904_03635
import Mathlib

namespace OMA.R_arxiv_1904_03635_R1
open OMA.S_arxiv_1904_03635
open scoped TensorProduct

/-- Generate the kernel modulo squares using field norms from finite
splitting extensions. No reduced norm appears in this hypothesis. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 → CohomologicalBound F →
    ∀ (n : ℕ) (a b : Fin n → Fˣ) (u : Fˣ),
    (∑ i, symbol ![a i, b i, u]) ∈ relations F 3 →
    ∃ s : Fˣ, u / s ^ 2 ∈ Submonoid.closure {v : Fˣ |
      ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Module.Finite F E),
        Nonempty (E ⊗[F] QuaternionProduct a b ≃ₐ[E] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) E) ∧
        ∃ t : Eˣ, Algebra.norm F (t : E) = (v : F)}

/-- The norm principle for a single finite splitting extension. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (a b : Fin n → Fˣ)
    (split : AlgebraicClosure F ⊗[F] QuaternionProduct a b ≃ₐ[AlgebraicClosure F]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (AlgebraicClosure F))
    (E : Type) [Field E] [Algebra F E] [Module.Finite F E],
    Nonempty (E ⊗[F] QuaternionProduct a b ≃ₐ[E] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) E) →
    ∀ t : Eˣ, ∃ x : QuaternionProduct a b,
      Matrix.det (split (1 ⊗ₜ[F] x)) =
        algebraMap F (AlgebraicClosure F) (Algebra.norm F (t : E))

/-- Vanishing on direct reduced norms without the dimension assumption. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
    ∀ (n : ℕ) (a b : Fin n → Fˣ)
    (split : AlgebraicClosure F ⊗[F] QuaternionProduct a b ≃ₐ[AlgebraicClosure F]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (AlgebraicClosure F))
    (x : QuaternionProduct a b) (v : Fˣ),
    Matrix.det (split (1 ⊗ₜ[F] x)) = algebraMap F (AlgebraicClosure F) (v : F) →
    (∑ i, symbol ![a i, b i, v]) ∈ relations F 3

lemma square_step {F : Type} [Field F] (a b v s : Fˣ) :
    symbol ![a,b,v * s ^ 2] - symbol ![a,b,v] ∈ relations F 3 := by
  have mul (x y : Fˣ) :
      symbol ![a,b,x * y] - symbol ![a,b,x] - symbol ![a,b,y] ∈ relations F 3 := by
    have e (z : Fˣ) : Function.update ![a,b,v] (2 : Fin 3) z = ![a,b,z] := by
      funext i
      fin_cases i <;> simp [Function.update]
    apply Submodule.subset_span
    exact Or.inl ⟨![a,b,v], 2, x, y, by simp only [e]⟩
  have hs := mul s s
  rw [sub_sub, ← two_nsmul, ZModModule.char_nsmul_eq_zero 2, sub_zero, ← pow_two] at hs
  have h := (relations F 3).add_mem (mul v (s ^ 2)) hs
  rw [sub_add_cancel] at h
  exact h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1904_03635.main := by
  intro generate lift vanish F _ hF cd n a b split u
  constructor
  · intro h
    obtain ⟨s, hs⟩ := generate F hF cd n a b u h
    have norm : ∃ x : QuaternionProduct a b, Matrix.det (split (1 ⊗ₜ[F] x)) =
        algebraMap F (AlgebraicClosure F) ((u / s ^ 2 : Fˣ) : F) := by
      generalize u / s ^ 2 = z at hs ⊢
      induction hs using Submonoid.closure_induction with
      | mem v hv =>
        obtain ⟨E, _, _, _, he, t, ht⟩ := hv
        rw [← ht]
        exact lift F n a b split E he t
      | one => exact ⟨1, by simp [← Algebra.TensorProduct.one_def]⟩
      | mul v w _ _ hv hw =>
        obtain ⟨x, hx⟩ := hv
        obtain ⟨y, hy⟩ := hw
        refine ⟨x * y, ?_⟩
        have e : (1 : AlgebraicClosure F) ⊗ₜ[F] (x * y) =
            (1 ⊗ₜ[F] x) * (1 ⊗ₜ[F] y) := by
          exact map_mul (Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F)) x y
        rw [e, map_mul, Matrix.det_mul, hx, hy, Units.val_mul, map_mul]
    obtain ⟨x, hx⟩ := norm
    refine ⟨x, s, ?_⟩
    rw [hx, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, div_mul_cancel]
  · rintro ⟨x, s, hx⟩
    let v := u / s ^ 2
    have eq : v * s ^ 2 = u := div_mul_cancel _ _
    have hv : Matrix.det (split (1 ⊗ₜ[F] x)) = algebraMap F (AlgebraicClosure F) (v : F) := by
      apply mul_right_cancel₀ ((map_ne_zero (algebraMap F (AlgebraicClosure F))).mpr
        (pow_ne_zero 2 s.ne_zero))
      rw [hx, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, eq]
    have hm := (relations F 3).sum_mem (t := Finset.univ) (fun i _ => square_step (a i) (b i) v s)
    rw [Finset.sum_sub_distrib, eq] at hm
    simpa only [sub_add_cancel] using (relations F 3).add_mem hm (vanish F hF n a b split x v hv)

end OMA.R_arxiv_1904_03635_R1
