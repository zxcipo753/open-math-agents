import OMAStatements.S_arxiv_2205_05408

namespace OMA.R_arxiv_2205_05408_R1

open OMA.S_arxiv_2205_05408
open MvPolynomial TensorProduct

def H1 : Prop :=
  ∀ (n : ℕ) (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j)),
    (∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
        p ∈ homogeneousSubmodule (Fin n) ℚ j → Ideal.Quotient.mk (I n) p = (x : Coinv n) →
        ((act j σ x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p)) →
    ∀ i : ℕ, 1 ≤ i → i % 2 = 0 →
      ∃ f : (H n (i - 1) ⊗[ℚ] H n (i + 1)) →ₗ[ℚ] (H n i ⊗[ℚ] H n i),
        Function.Injective f ∧
        ∀ σ : Equiv.Perm (Fin n),
          f ∘ₗ TensorProduct.map (act (i - 1) σ) (act (i + 1) σ) =
            TensorProduct.map (act i σ) (act i σ) ∘ₗ f

def H2 : Prop :=
  ∀ (n : ℕ) (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j)),
    (∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
        p ∈ homogeneousSubmodule (Fin n) ℚ j → Ideal.Quotient.mk (I n) p = (x : Coinv n) →
        ((act j σ x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p)) →
    ∀ i : ℕ, 1 ≤ i → i % 2 = 1 →
      ∃ f : (H n (i - 1) ⊗[ℚ] H n (i + 1)) →ₗ[ℚ] (H n i ⊗[ℚ] H n i),
        Function.Injective f ∧
        ∀ σ : Equiv.Perm (Fin n),
          f ∘ₗ TensorProduct.map (act (i - 1) σ) (act (i + 1) σ) =
            TensorProduct.map (act i σ) (act i σ) ∘ₗ f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2205_05408.main := by
  intro heven hodd n act hact i hi
  by_cases hp : i % 2 = 0
  · exact heven n act hact i hi hp
  · exact hodd n act hact i hi (by omega)

end OMA.R_arxiv_2205_05408_R1
