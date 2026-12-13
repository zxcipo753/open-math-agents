import OMAReductions.R_KummerVandiver_kummer_vandiver_R1_H2_R1
import Mathlib

/-!
# Small-Prime Regularity Elimination (p ∈ {5, 7}), Even Exponent Parity, and Mod-4 Splitting for Kummer-Vandiver

Refines `KummerVandiver.kummer_vandiver.R1.H2.R1.H2` by proving unconditionally:
1. Both `p = 5` and `p = 7` are regular primes: `(bernoulli 2).num = 1` and
   `(bernoulli 4).num = -1` are not divisible by `5` or `7`, forcing `11 ≤ p`.
2. For every odd prime `p ≥ 11` and even `r` with `2 ≤ r ≤ p - 3`, the complementary exponent
   `p - 1 - r` is even and satisfies `2 ≤ p - 1 - r`.
3. Splits the remaining irregular primes by their mod-4 residue into `p % 4 = 1` (`H1`, `13 ≤ p`)
   and `p % 4 = 3` (`H2`, `11 ≤ p`, automatically excluding `p = 37`).
-/

namespace OMA.R_KummerVandiver_kummer_vandiver_R1_H2_R1_H2_R1

private lemma bernoulli_two_num : (bernoulli 2).num = 1 := by
  have h : bernoulli 2 = 1 / 6 := by
    norm_num [bernoulli, bernoulli', Finset.sum_range_succ, Nat.choose]
  rw [h]
  norm_num

private lemma bernoulli_four_num : (bernoulli 4).num = -1 := by
  have h : bernoulli 4 = -1 / 30 := by
    norm_num [bernoulli, bernoulli', Finset.sum_range_succ, Nat.choose]
  rw [h]
  norm_num

private lemma irregular_prime_ge_eleven {n r : ℕ} (hp : n.Prime) (h5 : 5 ≤ n)
    (hr2 : 2 ≤ r) (hrhi : r ≤ n - 3) (heven : Even r) (hbern : (n : ℤ) ∣ (bernoulli r).num) :
    11 ≤ n := by
  by_contra hlt
  rcases heven with ⟨k, rfl⟩
  have hsmall : n = 5 ∨ n = 7 := by
    interval_cases n <;> first | (exfalso; revert hp; decide) | omega
  rcases hsmall with rfl | rfl
  · have hk : k = 1 := by omega
    subst hk
    rw [show 1 + 1 = 2 by rfl, bernoulli_two_num] at hbern
    omega
  · have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · rw [show 1 + 1 = 2 by rfl, bernoulli_two_num] at hbern; omega
    · rw [show 2 + 2 = 4 by rfl, bernoulli_four_num] at hbern; omega

/-- Irregular primes `p ≡ 1 (mod 4)` with `13 ≤ p`, even complementary exponent `n - 1 - r ≥ 2`,
and `(p, r) ≠ (37, 32)`. -/
def H1 : Prop :=
  ∀ (p : ℕ+), p.Prime → 13 ≤ (p : ℕ) → (p : ℕ) % 4 = 1 →
    let n : ℕ := p
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 3 → Even r → Even (n - 1 - r) → 2 ≤ n - 1 - r →
      (n : ℤ) ∣ (bernoulli r).num → ¬ (n = 37 ∧ r = 32) →
      ∃ q : ℕ, q.Prime ∧ n ∣ q - 1 ∧ ∃ z : ZMod q, IsPrimitiveRoot z n ∧
        ¬ ∃ y : ZMod q, y ^ n =
          (Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
            let d := (c * ((n + 1) / 2)) % n
            (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))

/-- Irregular primes `p ≡ 3 (mod 4)` with `11 ≤ p` and even complementary exponent `n - 1 - r ≥ 2`
(automatically disjoint from `(37, 32)`). -/
def H2 : Prop :=
  ∀ (p : ℕ+), p.Prime → 11 ≤ (p : ℕ) → (p : ℕ) % 4 = 3 →
    let n : ℕ := p
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 3 → Even r → Even (n - 1 - r) → 2 ≤ n - 1 - r →
      (n : ℤ) ∣ (bernoulli r).num →
      ∃ q : ℕ, q.Prime ∧ n ∣ q - 1 ∧ ∃ z : ZMod q, IsPrimitiveRoot z n ∧
        ¬ ∃ y : ZMod q, y ^ n =
          (Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
            let d := (c * ((n + 1) / 2)) % n
            (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))

theorem main : H1 → H2 → OMA.R_KummerVandiver_kummer_vandiver_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [OMA.R_KummerVandiver_kummer_vandiver_R1_H2_R1.H2]
  intro p hp h5 hodd r hr2 hrhi heven hbern hne37
  have h11 : 11 ≤ (p : ℕ) := irregular_prime_ge_eleven hp h5 hr2 hrhi heven hbern
  have hexp_even : Even ((p : ℕ) - 1 - r) := by
    rcases hodd with ⟨t, ht⟩
    rcases heven with ⟨u, hu⟩
    refine ⟨t - u, ?_⟩
    omega
  have hexp_ge2 : 2 ≤ (p : ℕ) - 1 - r := by omega
  have hmod4 : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by
    rcases hodd with ⟨t, ht⟩
    omega
  rcases hmod4 with h1m | h3m
  · exact h1 p hp (by omega) h1m r hr2 hrhi heven hexp_even hexp_ge2 hbern hne37
  · exact h2 p hp h11 h3m r hr2 hrhi heven hexp_even hexp_ge2 hbern

end OMA.R_KummerVandiver_kummer_vandiver_R1_H2_R1_H2_R1
