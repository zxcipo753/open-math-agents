import FormalConjectures.ErdosProblems.«891»

/-!
# Primorial-6 Simplification and Parity Split of Erdos Problem 891

Evaluates the `k = 2` primorial `∏ i ∈ range 2, i.nth Nat.Prime = 6` directly in `main`
and splits higher `k ≥ 3` into odd and even `k`.
-/

namespace OMA.R_Erdos891_erdos_891_R3

open Nat Filter Finset
open scoped ArithmeticFunction.omega

/-- Base case `k = 2`: every interval `[n, n + 6)` eventually contains an integer with `ω m > 2`. -/
def H1 : Prop :=
  ∀ᶠ n in atTop, ∃ m ∈ Ico n (n + 6), 2 < ω m

/-- Higher odd values `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k ≥ 3, Odd k → ∀ᶠ n in atTop,
    ∃ m ∈ Ico n (n + ∏ i ∈ range k, i.nth Nat.Prime), k < ω m

/-- Higher even values `k ≥ 4`. -/
def H3 : Prop :=
  ∀ k ≥ 4, Even k → ∀ᶠ n in atTop,
    ∃ m ∈ Ico n (n + ∏ i ∈ range k, i.nth Nat.Prime), k < ω m

private lemma primorial_two : (∏ i ∈ range 2, i.nth Nat.Prime) = 6 := by
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  norm_num

theorem main : H1 → H2 → H3 → type_of% @Erdos891.erdos_891 := by
  intro h1 h2 h3 k hk
  by_cases hk2 : k = 2
  · subst hk2
    dsimp only [H1] at h1
    simpa only [primorial_two] using h1
  · rcases Nat.even_or_odd k with hev | hodd
    · exact h3 k (by obtain ⟨r, hr⟩ := hev; omega) hev
    · exact h2 k (by omega) hodd

end OMA.R_Erdos891_erdos_891_R3
