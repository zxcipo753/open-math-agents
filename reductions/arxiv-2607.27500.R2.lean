import OMAStatements.S_arxiv_2607_27500

/-!
Reduction R2 for `arxiv-2607.27500`.

Splits Quillen's conjecture on the `p`-subgroup poset by the prime `p`:
* `H1`: prime `p = 2`;
* `H2`: odd primes `p > 2`.
-/

namespace OMA.R_arxiv_2607_27500_R2

open OMA.S_arxiv_2607_27500

/-- Quillen's conjecture for the prime `p = 2`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ContractibleSpace (realization 2 G) →
      ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup 2 P

/-- Quillen's conjecture for odd primes `p > 2`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 2 < p → ∀ (G : Type) [Group G] [Finite G],
    ContractibleSpace (realization p G) →
      ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_27500.main := by
  intro h1 h2 p hp G _ _ hcon
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hpeq : p = 2
  · subst hpeq
    exact h1 G hcon
  · exact h2 p hp (by omega) G hcon

end OMA.R_arxiv_2607_27500_R2
