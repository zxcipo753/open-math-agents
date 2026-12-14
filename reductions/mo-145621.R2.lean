import OMAStatements.S_mo_145621

/-!
# Reduce mo-145621 by splitting quadric biholomorphism extensions into dimensions n = 1, n = 2, and n ≥ 3

Splits the quadratic-preserving entire extension problem for biholomorphic automorphisms of
`Quadric n` into `n = 1` (`H1`), `n = 2` (`H2`), and `n ≥ 3` (`H3`).
-/

namespace OMA.R_mo_145621_R2

open OMA.S_mo_145621

/-- Entire quadratic-preserving extension of biholomorphisms of `Quadric 1`. -/
def H1 : Prop :=
  ∀ g : Quadric 1 ≃ Quadric 1, IsBiholomorphic g →
    ∃ F : Space 1 → Space 1, Differentiable ℂ F ∧ Extends F g ∧
      ∀ z : Space 1, quadratic (F z) = quadratic z

/-- Entire quadratic-preserving extension of biholomorphisms of `Quadric 2`. -/
def H2 : Prop :=
  ∀ g : Quadric 2 ≃ Quadric 2, IsBiholomorphic g →
    ∃ F : Space 2 → Space 2, Differentiable ℂ F ∧ Extends F g ∧
      ∀ z : Space 2, quadratic (F z) = quadratic z

/-- Entire quadratic-preserving extension of biholomorphisms of `Quadric n` for `n ≥ 3`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ g : Quadric n ≃ Quadric n, IsBiholomorphic g →
    ∃ F : Space n → Space n, Differentiable ℂ F ∧ Extends F g ∧
      ∀ z : Space n, quadratic (F z) = quadratic z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_145621.main := by
  intro h1 h2 h3 n hn g hbih
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 g hbih
  · by_cases hn2 : n = 2
    · subst hn2
      exact h2 g hbih
    · exact h3 n (by omega) g hbih

end OMA.R_mo_145621_R2
