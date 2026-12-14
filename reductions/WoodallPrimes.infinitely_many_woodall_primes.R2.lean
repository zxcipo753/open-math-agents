import FormalConjectures.Wikipedia.WoodalPrimes

/-!
# Reduction for Infinitely Many Woodall Primes

We unconditionally prove the modulo-`6` congruence obstruction for Woodall primes:
for any `k > 1`, if `k % 6 = 4` or `k % 6 = 5`, then `3 ∣ (k * 2 ^ k - 1)` while
`k * 2 ^ k - 1 > 3`, so `k * 2 ^ k - 1` cannot be prime.
We then decompose the infinitude of Woodall primes into two stages:
* `H1`: infinitely many `k > 1` with `k % 6 < 4` such that `k * 2 ^ k - 1` has no prime factor `< 10`,
* `H2`: upgrading `H1` to infinitely many Woodall primes `k > 1` with `k % 6 < 4`.
-/

namespace OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R2

private lemma two_pow_mod_three (k : ℕ) :
    (k % 2 = 0 → 2 ^ k % 3 = 1) ∧ (k % 2 = 1 → 2 ^ k % 3 = 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    constructor
    · intro hev
      have hm : m % 2 = 1 := by omega
      have h2m := ih.2 hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    · intro hodd
      have hm : m % 2 = 0 := by omega
      have h2m := ih.1 hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega

private lemma mod_six_lt_four {k : ℕ} (hk : 1 < k) (hp : (k * 2 ^ k - 1).Prime) :
    k % 6 < 4 := by
  by_contra hge
  have hcases : k % 6 = 4 ∨ k % 6 = 5 := by omega
  have hk4 : 4 ≤ k := by omega
  have hpow16 : 16 ≤ 2 ^ k := by
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
    simpa using this
  have hprod_ge : 4 * 16 ≤ k * 2 ^ k := Nat.mul_le_mul hk4 hpow16
  have hval : 4 < k * 2 ^ k - 1 := by omega
  have hdvd3 : 3 ∣ k * 2 ^ k - 1 := by
    rcases hcases with h4 | h5
    · have h2 := (two_pow_mod_three k).1 (by omega)
      have hprod : (k * 2 ^ k) % 3 = 1 := by
        rw [Nat.mul_mod, h2]
        have : k % 3 = 1 := by omega
        omega
      omega
    · have h2 := (two_pow_mod_three k).2 (by omega)
      have hprod : (k * 2 ^ k) % 3 = 1 := by
        rw [Nat.mul_mod, h2]
        have : k % 3 = 2 := by omega
        omega
      omega
  rcases (Nat.dvd_prime hp).mp hdvd3 with h1 | heq
  · omega
  · omega

def H1 : Prop :=
  {k : ℕ | 1 < k ∧ k % 6 < 4 ∧ ∀ p : ℕ, p.Prime → p < 10 → ¬ p ∣ (k * 2 ^ k - 1)}.Infinite

def H2 : Prop :=
  {k : ℕ | 1 < k ∧ k % 6 < 4 ∧ ∀ p : ℕ, p.Prime → p < 10 → ¬ p ∣ (k * 2 ^ k - 1)}.Infinite →
  {k : ℕ | 1 < k ∧ k % 6 < 4 ∧ (k * 2 ^ k - 1).Prime}.Infinite

theorem main : H1 → H2 → type_of% @WoodallPrimes.infinitely_many_woodall_primes := by
  intro h1 h2
  apply (h2 h1).mono
  intro k ⟨hk, _, hp⟩
  have _ := mod_six_lt_four hk hp
  exact ⟨hk, hp⟩

end OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R2
