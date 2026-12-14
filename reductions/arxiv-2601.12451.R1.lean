import OMAStatements.S_arxiv_2601_12451

/-!
Reduction R1 for `arxiv-2601.12451`.

Splits the minimum-word cone structure theorem for dual projective geometric codes by prime
characteristic `p`:
* `H1`: characteristic `p = 2` (binary even sets);
* `H2`: odd prime characteristics `p > 2`.
-/

namespace OMA.R_arxiv_2601_12451_R1

open OMA.S_arxiv_2601_12451

/-- Minimum-word cone decomposition over finite fields of characteristic `2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    ∀ n : ℕ, 2 < n →
      let V := Fin (n + 1) → K
      let W : Submodule K V := ⊤
      ∀ f : PointIn W → ZMod 2, IsMinimumWord W f →
        ∃ R plane : Submodule K V,
          Module.finrank K R = n - 2 ∧ Module.finrank K plane = 3 ∧ IsCompl R plane ∧
          ∃ g : PointIn plane → ZMod 2, IsMinimumWord plane g ∧
            ∀ P : PointIn W,
              (P.val ≤ R → f P = 0) ∧
              (¬ P.val ≤ R → ∃ Q : PointIn plane, Q.val = (R ⊔ P.val) ⊓ plane ∧ f P = g Q)

/-- Minimum-word cone decomposition over finite fields of odd prime characteristic `p > 2`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 2 < p → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
    ∀ n : ℕ, 2 < n →
      let V := Fin (n + 1) → K
      let W : Submodule K V := ⊤
      ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
        ∃ R plane : Submodule K V,
          Module.finrank K R = n - 2 ∧ Module.finrank K plane = 3 ∧ IsCompl R plane ∧
          ∃ g : PointIn plane → ZMod p, IsMinimumWord plane g ∧
            ∀ P : PointIn W,
              (P.val ≤ R → f P = 0) ∧
              (¬ P.val ≤ R → ∃ Q : PointIn plane, Q.val = (R ⊔ P.val) ⊓ plane ∧ f P = g Q)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_12451.main := by
  intro h1 h2 p hp K _ _ _ n hn
  dsimp only
  intro f hf
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hpeq : p = 2
  · subst hpeq
    exact h1 K n hn f hf
  · exact h2 p hp (by omega) K n hn f hf

end OMA.R_arxiv_2601_12451_R1
