import OMAStatements.S_mo_117659

/-!
# Reduce mo-117659 by separating the 2-sphere from higher-dimensional spheres

Splits the circle-preserving characterization of Möbius transformations on `S^n` (`n > 1`) into
the classical two-sphere `n = 2` (`H1`) and higher-dimensional spheres `n ≥ 3` (`H2`).
-/

namespace OMA.R_mo_117659_R2

open OMA.S_mo_117659

/-- Circle-preserving maps of `S^2` with non-coplanar image points are Möbius transformations. -/
def H1 : Prop :=
  ∀ (f : Sph 2 → Sph 2),
    (∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsRoundSphere 2 2 C →
      ∃ C' : Set (EuclideanSpace ℝ (Fin 3)), IsRoundSphere 2 2 C' ∧
        ∀ x : Sph 2, (x : EuclideanSpace ℝ (Fin 3)) ∈ C →
          ((f x : Sph 2) : EuclideanSpace ℝ (Fin 3)) ∈ C') →
    (∃ p : Fin 5 → Sph 2, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
      ∀ i : Fin 5, ¬ ∃ T : Set (EuclideanSpace ℝ (Fin 3)), IsRoundSphere 2 2 T ∧
        ∀ j : Fin 5, j ≠ i → ((p j : Sph 2) : EuclideanSpace ℝ (Fin 3)) ∈ T) →
    IsMobius 2 f

/-- Circle-preserving maps of `S^n` (`n ≥ 3`) with general-position image points are Möbius transformations. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (f : Sph n → Sph n),
    (∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C →
      ∃ C' : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n 2 C' ∧
        ∀ x : Sph n, (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ C →
          ((f x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ C') →
    (∃ p : Fin (n + 3) → Sph n, Function.Injective p ∧ (∀ i, p i ∈ Set.range f) ∧
      ∀ i : Fin (n + 3), ¬ ∃ T : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRoundSphere n n T ∧
        ∀ j : Fin (n + 3), j ≠ i → ((p j : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) ∈ T) →
    IsMobius n f

theorem main : H1 → H2 → type_of% @OMA.S_mo_117659.main := by
  intro h1 h2 n hn f hcirc hgp
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 f hcirc hgp
  · exact h2 n (by omega) f hcirc hgp

end OMA.R_mo_117659_R2
