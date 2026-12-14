import FormalConjectures.ErdosProblems.«386»

/-!
# Triangular-Number (`k = 2`) Specialization Reduction for Erdős Problem 386 (`R2`)

Reduces `Erdos386.erdos_386` to the `k = 2` regime `C(n, 2) = n * (n - 1) / 2`:
- `H1`: Arithmetic identity: for `4 ≤ n`, if `n * (n - 1) = 2 * ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i`,
  then `n.choose 2 = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i`.
- `H2`: Infinitely many `n` satisfy `n * (n - 1) = 2 * ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i`
  for some `p, q : ℕ`.
-/

namespace OMA.R_Erdos386_erdos_386_R2

open Nat

/-- Bridge from `n * (n - 1) = 2 * P` to `n.choose 2 = P` for consecutive-prime products. -/
def H1 : Prop :=
  ∀ n p q : ℕ, 4 ≤ n →
    n * (n - 1) = 2 * ∏ i ∈ Finset.Ico p q, nth Nat.Prime i →
    n.choose 2 = ∏ i ∈ Finset.Ico p q, nth Nat.Prime i

/-- Arbitrarily large `n` with `n * (n - 1)` equal to twice a product of consecutive primes. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ p q : ℕ,
    n * (n - 1) = 2 * ∏ i ∈ Finset.Ico p q, nth Nat.Prime i

theorem main : H1 → H2 → type_of% @Erdos386.erdos_386 := by
  intro h1 h2
  rw [Filter.frequently_atTop]
  intro N
  rcases h2 (max N 4) with ⟨n, hn, p, q, hprod⟩
  refine ⟨n, le_trans (le_max_left N 4) hn, 2, le_rfl, ?_, p, q,
    h1 n p q (le_trans (le_max_right N 4) hn) hprod⟩
  have h4 : 4 ≤ n := le_trans (le_max_right N 4) hn
  omega

end OMA.R_Erdos386_erdos_386_R2
