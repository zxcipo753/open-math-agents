import OMAStatements.S_wp_catalan_s_mersenne_conjecture

/-!
# Reduction of Catalan's Mersenne Conjecture via the Lucas-Lehmer Test

We reduce the existence of a composite Catalan-Mersenne number to the Lucas-Lehmer
congruence criterion:

- `H1`: Some Catalan-Mersenne number `c n` (`n ≥ 2`) has a nonzero Lucas-Lehmer residue
  after `c (n - 1) - 2` squaring-minus-two iterations modulo `c n`.
- `H2`: Necessity of the Lucas-Lehmer primality test: for every `p ≥ 3` such that
  `2 ^ p - 1` is prime, the `(p - 2)`-th Lucas-Lehmer iterate starting at `4` vanishes
  modulo `2 ^ p - 1`.
-/

namespace OMA.R_wp_catalan_s_mersenne_conjecture_R1

open OMA.S_wp_catalan_s_mersenne_conjecture

/-- Subgoal 1: For some `n ≥ 2`, the Lucas-Lehmer iterate for `catalanMersenne n`
does not vanish modulo `catalanMersenne n`. -/
def H1 : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧
    Nat.iterate (fun x => (x * x + (catalanMersenne n - 2)) % catalanMersenne n)
      (catalanMersenne (n - 1) - 2) (4 % catalanMersenne n) ≠ 0

/-- Subgoal 2: Necessity of the Lucas-Lehmer test for Mersenne primes `2 ^ p - 1` (`p ≥ 3`). -/
def H2 : Prop :=
  ∀ p : ℕ, 3 ≤ p → Nat.Prime (2 ^ p - 1) →
    Nat.iterate (fun x => (x * x + ((2 ^ p - 1) - 2)) % (2 ^ p - 1))
      (p - 2) (4 % (2 ^ p - 1)) = 0

private lemma three_le_catalanMersenne_succ : ∀ k : ℕ, 3 ≤ catalanMersenne (k + 1)
  | 0 => by decide
  | k + 1 => by
      have ih : 3 ≤ catalanMersenne (k + 1) := three_le_catalanMersenne_succ k
      have hpow : 2 ^ 3 ≤ 2 ^ catalanMersenne (k + 1) := Nat.pow_le_pow_right (by omega) ih
      change 3 ≤ 2 ^ catalanMersenne (k + 1) - 1
      omega

theorem main : H1 → H2 → type_of% @OMA.S_wp_catalan_s_mersenne_conjecture.main := by
  intro h1 h2
  rcases h1 with ⟨n, hn, hne⟩
  have hnk : n = (n - 2) + 2 := by omega
  generalize n - 2 = k at hnk
  subst hnk
  refine ⟨k + 2, fun hp => hne ?_⟩
  have hge3 : 3 ≤ catalanMersenne (k + 1) := three_le_catalanMersenne_succ k
  have hp' : Nat.Prime (2 ^ catalanMersenne (k + 1) - 1) := hp
  have hll := h2 (catalanMersenne (k + 1)) hge3 hp'
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  exact hll

end OMA.R_wp_catalan_s_mersenne_conjecture_R1
