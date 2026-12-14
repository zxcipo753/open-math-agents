import OMAStatements.S_arxiv_2504_16678

namespace OMA.R_arxiv_2504_16678_R2

open OMA.S_arxiv_2504_16678
open MeasureTheory

def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C : Fin (n - 2 * k) → Polytope n),
    (∀ i, coneRepresentative E (C i)) →
    ∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []

def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n - 2 * k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    ∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_16678.main := by
  intro hhl hhr n hn E hspan k hk C₀ hC₀ C hC
  exact ⟨hhl n hn E hspan k hk C hC, hhr n hn E hspan k hk C₀ hC₀ C hC⟩

end OMA.R_arxiv_2504_16678_R2
