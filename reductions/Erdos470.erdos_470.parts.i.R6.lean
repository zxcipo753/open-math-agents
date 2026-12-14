import FormalConjectures.ErdosProblems.«470»

/-!
# Explicit Divisor-Sum Witness Reduction for Odd Weird Numbers (`R6`)

Reduces `Erdos470.erdos_470.parts.i` (`∃ n, n.Weird ∧ Odd n`) to:
- `H1`: Arithmetic characterization bridge: any odd `n ≥ 1` with `2 * n < ∑ d ∈ n.divisors, d`
  and no subset `S ⊆ n.properDivisors` summing to `n` satisfies `n.Weird`.
- `H2`: Existence of an odd integer `n ≥ 1000` with `2 * n < ∑ d ∈ n.divisors, d` and no subset
  `S ⊆ n.properDivisors` summing to `n`.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R6

/-- Divisor-sum abundance and non-semiperfectness imply `n.Weird`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n →
    2 * n < ∑ d ∈ n.divisors, d →
    (∀ S ⊆ n.properDivisors, ∑ d ∈ S, d ≠ n) →
    n.Weird

/-- Existence of an odd abundant non-semiperfect integer `n ≥ 1000`. -/
def H2 : Prop :=
  ∃ n : ℕ, 1000 ≤ n ∧ Odd n ∧
    2 * n < ∑ d ∈ n.divisors, d ∧
    ∀ S ⊆ n.properDivisors, ∑ d ∈ S, d ≠ n

theorem main : H1 → H2 → type_of% @Erdos470.erdos_470.parts.i := by
  intro h1 h2
  rcases h2 with ⟨n, hn, hodd, hab, hns⟩
  exact ⟨n, h1 n (by omega) hodd hab hns, hodd⟩

end OMA.R_Erdos470_erdos_470_parts_i_R6
