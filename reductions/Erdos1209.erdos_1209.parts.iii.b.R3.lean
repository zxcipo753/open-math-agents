import FormalConjectures.ErdosProblems.«1209»
import Mathlib

/-!
# Small-Prime Sieve and Large-Prime Tail Split for Squarefree Fermat Shifts (Erdos1209.erdos_1209.parts.iii.b)

Decomposes the existence of `n` such that `n + 2^(2^k)` is squarefree for all `k` into a
small-prime congruence witness excluding all prime squares `p^2` with `p < 100` (`H1`) and
a large-prime tail exclusion for all primes `p ≥ 100` (`H2`), assembling `Squarefree` via
`Nat.squarefree_iff_prime_squarefree`.
-/

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_b_R3

/-- Small-prime sieve witness: some `n` avoids `p^2 ∣ n + 2^(2^k)` for every prime `p < 100`. -/
def H1 : Prop :=
  ∃ n : ℕ, ∀ k : ℕ, ∀ p : ℕ, p.Prime → p < 100 → ¬ p ^ 2 ∣ n + 2 ^ (2 ^ k)

/-- Large-prime tail: any small-prime sieved `n` also avoids `p^2 ∣ n + 2^(2^k)` for every prime `p ≥ 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ k : ℕ, ∀ p : ℕ, p.Prime → p < 100 → ¬ p ^ 2 ∣ n + 2 ^ (2 ^ k)) →
    ∀ k : ℕ, ∀ p : ℕ, p.Prime → 100 ≤ p → ¬ p ^ 2 ∣ n + 2 ^ (2 ^ k)

theorem main : H1 → H2 → type_of% @Erdos1209.erdos_1209.parts.iii.b := by
  intro h1 h2
  rcases h1 with ⟨n, hsmall⟩
  refine ⟨n, fun k => ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  rw [← sq] at hdvd
  by_cases hlt : p < 100
  · exact hsmall k p hp hlt hdvd
  · exact h2 n hsmall k p hp (by omega) hdvd

end OMA.R_Erdos1209_erdos_1209_parts_iii_b_R3
