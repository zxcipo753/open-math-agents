import FormalConjectures.Wikipedia.RudinsConjecture

/-!
# Small-Order (`6 ≤ N ≤ 12`) vs. Higher-Order (`12 < N`) Split for Rudin's Uniqueness Conjecture (`R2`)

Splits `RudinsConjecture.rudins_conjecture_unique` into:
- `H1`: Small finite range `6 ≤ N ≤ 12`.
- `H2`: Higher range `12 < N`.
-/

namespace OMA.R_RudinsConjecture_rudins_conjecture_unique_R2

open RudinsConjecture

/-- Small finite range (`6 ≤ N ≤ 12`) of Rudin's uniqueness conjecture. -/
def H1 : Prop :=
  ∀ N : ℕ, 6 ≤ N → N ≤ 12 → ∀ q a : ℕ,
    IsNontrivial q a → Q N q a = Qmax N → q = 24

/-- Higher range (`12 < N`) of Rudin's uniqueness conjecture. -/
def H2 : Prop :=
  ∀ N : ℕ, 12 < N → ∀ q a : ℕ,
    IsNontrivial q a → Q N q a = Qmax N → q = 24

theorem main : H1 → H2 → type_of% @RudinsConjecture.rudins_conjecture_unique := by
  intro h1 h2 N hN q a hqa hmax
  by_cases hle : N ≤ 12
  · exact h1 N hN hle q a hqa hmax
  · exact h2 N (lt_of_not_ge hle) q a hqa hmax

end OMA.R_RudinsConjecture_rudins_conjecture_unique_R2
