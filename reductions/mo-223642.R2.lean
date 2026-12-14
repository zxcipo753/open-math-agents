import OMAStatements.S_mo_223642

/-!
# Reduce mo-223642 by separating low-dimensional (d ≤ 3) from higher-dimensional (d ≥ 4) origin-symmetric polytopes

Splits antipode preservation by combinatorial automorphisms of origin-symmetric convex
polytopes into low dimensions `d ≤ 3` (`H1`) and higher dimensions `d ≥ 4` (`H2`).
-/

namespace OMA.R_mo_223642_R2

open OMA.S_mo_223642

/-- Combinatorial automorphisms of origin-symmetric polytopes in dimension `d ≤ 3` preserve opposite vertices. -/
def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 3 → ∀ (P : Set (Space d)),
    (∃ S : Finset (Space d), S.Nonempty ∧ P = convexHull ℝ (S : Set (Space d))) →
    (∀ x ∈ P, -x ∈ P) →
    ∀ f : (P.extremePoints ℝ) ≃ (P.extremePoints ℝ),
      (∀ s, IsFaceVertexSet P s ↔ IsFaceVertexSet P (f '' s)) →
      ∀ x y : P.extremePoints ℝ, y.val = -x.val → (f y).val = -(f x).val

/-- Combinatorial automorphisms of origin-symmetric polytopes in dimension `d ≥ 4` preserve opposite vertices. -/
def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → ∀ (P : Set (Space d)),
    (∃ S : Finset (Space d), S.Nonempty ∧ P = convexHull ℝ (S : Set (Space d))) →
    (∀ x ∈ P, -x ∈ P) →
    ∀ f : (P.extremePoints ℝ) ≃ (P.extremePoints ℝ),
      (∀ s, IsFaceVertexSet P s ↔ IsFaceVertexSet P (f '' s)) →
      ∀ x y : P.extremePoints ℝ, y.val = -x.val → (f y).val = -(f x).val

theorem main : H1 → H2 → type_of% @OMA.S_mo_223642.main := by
  intro h1 h2 d P hpoly hsym f hface x y hxy
  by_cases hd3 : d ≤ 3
  · exact h1 d hd3 P hpoly hsym f hface x y hxy
  · exact h2 d (by omega) P hpoly hsym f hface x y hxy

end OMA.R_mo_223642_R2
