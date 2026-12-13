import FormalConjectures.ErdosProblems.«342»

/-!
# Strict-Monotonicity and Unbounded-Twin-Value Reduction for Ulam's Sequence (`Erdos342.parts.i`, `R2`)

Reduces `Erdos342.erdos_342.parts.i` (`Set.Infinite {n | ∃ m, a m = a n + 2}`) to:
- `H1`: strict monotonicity of every Ulam sequence (`StrictMono a`),
- `H2`: existence of arbitrarily large twin Ulam values (`∀ B : ℕ, ∃ n, B < a n ∧ ∃ m, a m = a n + 2`).

Unconditionally deduces infinitude of the index set from `StrictMono a` and unboundedness of the
twin values via `Set.infinite_of_not_bddAbove`.
-/

namespace OMA.R_Erdos342_erdos_342_parts_i_R2

open Erdos342

/-- Every Ulam sequence is strictly increasing. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → StrictMono a

/-- Every Ulam sequence attains arbitrarily large twin values `a n` with `a m = a n + 2`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ B : ℕ, ∃ n : ℕ, B < a n ∧ ∃ m : ℕ, a m = a n + 2

theorem main : H1 → H2 → type_of% @Erdos342.erdos_342.parts.i := by
  intro h1 h2 a ha
  have hmono : StrictMono a := h1 a ha
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨n, hgt, hm⟩ := h2 a ha (a N)
  have hle : n ≤ N := hN hm
  have hale : a n ≤ a N := hmono.monotone hle
  omega

end OMA.R_Erdos342_erdos_342_parts_i_R2
