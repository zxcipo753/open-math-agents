import FormalConjectures.OpenQuantumProblems.«35»

/-!
# Unnormalized Perfect-Tensor Reduction for `AME(12, 6)` (`R2`)

Reduces `OpenQuantumProblem35.ame_12_6_open` (`ExistsAME 12 6`) to:
- `H1`: general normalization sufficiency (for any `N, D ≥ 1`, any complex tensor
  `T : Config N D → ℂ` whose every `⌊N / 2⌋`-party bipartition unfolding has orthonormal rows
  normalizes to an `AME(N, D)` state),
- `H2`: existence of an unnormalized complex tensor `T : Config 12 6 → ℂ` whose every
  `6`-party bipartition unfolding has orthonormal rows.
-/

namespace OMA.R_OpenQuantumProblem35_ame_12_6_open_R2

open OpenQuantumProblem35

/-- General normalization sufficiency from unnormalized perfect tensors to `ExistsAME N D`. -/
def H1 : Prop :=
  ∀ N D : ℕ, 1 ≤ N → 1 ≤ D →
    (∃ T : Config N D → ℂ,
      ∀ π : Equiv.Perm (Fin N), ∀ x y : Config (N / 2) D,
        (∑ z : Config (N - N / 2) D,
          T (permuteConfig π (combineFirst (N / 2) (Nat.div_le_self N 2) x z)) *
            star (T (permuteConfig π (combineFirst (N / 2) (Nat.div_le_self N 2) y z)))) =
          if x = y then 1 else 0) →
    ExistsAME N D

/-- Existence of an unnormalized perfect tensor for `AME(12, 6)`. -/
def H2 : Prop :=
  ∃ T : Config 12 6 → ℂ,
    ∀ π : Equiv.Perm (Fin 12), ∀ x y : Config (12 / 2) 6,
      (∑ z : Config (12 - 12 / 2) 6,
        T (permuteConfig π (combineFirst (12 / 2) (Nat.div_le_self 12 2) x z)) *
          star (T (permuteConfig π (combineFirst (12 / 2) (Nat.div_le_self 12 2) y z)))) =
        if x = y then 1 else 0

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_12_6_open := by
  intro h1 h2
  exact h1 12 6 (by omega) (by omega) h2

end OMA.R_OpenQuantumProblem35_ame_12_6_open_R2
