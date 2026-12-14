import OMAStatements.S_arxiv_1809_10938

/-!
Reduction R2 for `arxiv-1809.10938`.

Splits the dense simple-subset lemma for `η`-closed `d`-dimensional tensors into:
* `H1`: order-1 tensors (`d = 1`);
* `H2`: higher-order tensors (`d ≥ 2`).
-/

namespace OMA.R_arxiv_1809_10938_R2

open OMA.S_arxiv_1809_10938
open scoped BigOperators

/-- Dense simple-subset lemma for order-1 tensors (`d = 1`). -/
def H1 : Prop :=
  ∀ (η : ℝ), 0 < η →
    ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
      ∀ (n : Fin 1 → ℕ), (∀ i, 0 < n i) →
        ∀ A : Set (Tensor n), ClosedAt A η →
          ∃ C : Set (Tensor n), IsSimple C k ∧
            ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ)

/-- Dense simple-subset lemma for higher-order tensors (`d ≥ 2`). -/
def H2 : Prop :=
  ∀ (η : ℝ), 0 < η → ∀ (d : ℕ), 2 ≤ d →
    ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
      ∀ (n : Fin d → ℕ), (∀ i, 0 < n i) →
        ∀ A : Set (Tensor n), ClosedAt A η →
          ∃ C : Set (Tensor n), IsSimple C k ∧
            ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_10938.main := by
  intro h1 h2 η hη d hd
  by_cases hd1 : d = 1
  · subst hd1
    exact h1 η hη
  · exact h2 η hη d (by omega)

end OMA.R_arxiv_1809_10938_R2
