import FormalConjectures.Wikipedia.Gilbreath

/-!
# Base Case (`k = 1`) Discharge and Parity Split (`2 ≤ k`) for Gilbreath's Conjecture (`Gilbreath.gilbreath_conjecture.R2`)

Unconditionally proves the first difference `d 1 0 = |p₁ - p₀| = |3 - 2| = 1`, and splits
`2 ≤ k` into even-order differences (`H1`) and odd-order differences (`3 ≤ k`, `H2`).
-/

open Gilbreath

namespace OMA.R_Gilbreath_gilbreath_conjecture_R2

private lemma d_one_zero : d 1 0 = 1 := by
  simp only [d, zero_add, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  decide

/-- Even-order leading differences (`2 ≤ k`, `Even k`) equal `1`. -/
def H1 : Prop :=
  ∀ k : ℕ+, 2 ≤ (k : ℕ) → Even (k : ℕ) → d k 0 = 1

/-- Odd-order leading differences (`3 ≤ k`, `Odd k`) equal `1`. -/
def H2 : Prop :=
  ∀ k : ℕ+, 3 ≤ (k : ℕ) → Odd (k : ℕ) → d k 0 = 1

theorem main : H1 → H2 → type_of% @Gilbreath.gilbreath_conjecture := by
  intro h1 h2 k
  by_cases hk1 : (k : ℕ) = 1
  · rw [hk1]
    exact d_one_zero
  · have hkpos : 0 < (k : ℕ) := k.pos
    rcases Nat.even_or_odd (k : ℕ) with hev | hodd
    · exact h1 k (by omega) hev
    · obtain ⟨m, hm⟩ := hodd
      exact h2 k (by omega) ⟨m, hm⟩

end OMA.R_Gilbreath_gilbreath_conjecture_R2
