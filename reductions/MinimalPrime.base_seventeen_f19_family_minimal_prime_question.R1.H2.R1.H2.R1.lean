import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1
import Mathlib

/-!
For the base 17 family, separate two modular tests from a shifted
factorization equation. Put L = lcm(1,...,t²) and g = gcd(N-1,L).
If 17^(N-1) is 1 modulo N but 17^g - 1 is coprime to N, then at each
prime divisor p the order of 17 has a prime power divisor r exceeding t².
Since r divides both p-1 and N-1, the complementary factor is also 1 modulo r.

Writing the factors as 1+ra and 1+rb gives a sparse bilinear equation
with constant term 25 after clearing the base 17 geometric sum.
The two hypotheses ask for unbounded successes of the modular tests
and eventual exclusion of this equation, respectively. Both remain open.
-/

namespace OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1_H2_R1

/-- A single coprimality test excludes every order supported on
prime powers up to the cutoff, simultaneously at all prime factors. -/
private theorem order_obstruction {N p z : ℕ} (hN : 1 < N) (hp : p.Prime)
    (hdiv : p ∣ N) (htest : 17 ^ (N - 1) ≡ 1 [MOD N])
    (hcop : N.Coprime (17 ^ (Nat.gcd (N - 1) ((Finset.Icc 1 z).lcm id)) - 1)) :
    ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ z < q ^ e ∧ q ^ e ∣ p - 1 ∧ q ^ e ∣ N - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let d := orderOf (17 : ZMod p)
  let L := (Finset.Icc 1 z).lcm id
  have hpow : (17 : ZMod p) ^ (N - 1) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (htest.of_dvd hdiv)
    push_cast at h
    exact h
  have hu : (17 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
  have hmiss : ¬ d ∣ L := by
    intro hd
    have he : (17 : ZMod p) ^ (Nat.gcd (N - 1) L) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hdN hd)
    have he' : 1 ≡ 17 ^ (Nat.gcd (N - 1) L) [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      exact he.symm
    have hone := Nat.dvd_gcd hdiv he'.dvd'
    rw [hcop.gcd_eq_one] at hone
    exact hp.ne_one (Nat.eq_one_of_dvd_one hone)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hmiss
  push Not at hmiss
  obtain ⟨q, e, hq, hd, hout⟩ := hmiss
  have he : 0 < e := by
    by_contra! hz
    exact hout (by simp [Nat.eq_zero_of_le_zero hz])
  refine ⟨q, e, hq, he, ?_, hd.trans hdp, hd.trans hdN⟩
  by_contra! hz
  exact hout (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨pow_pos hq.pos e, hz⟩))

/-- A composite passing both tests has an ordered pair of nontrivial
factors in the same residue class modulo a large prime power. -/
private theorem shifted_factors {N z : ℕ} (hN : 1 < N) (hnp : ¬ N.Prime)
    (htest : 17 ^ (N - 1) ≡ 1 [MOD N])
    (hcop : N.Coprime (17 ^ (Nat.gcd (N - 1) ((Finset.Icc 1 z).lcm id)) - 1)) :
    ∃ q e a b : ℕ, q.Prime ∧ 0 < e ∧ z < q ^ e ∧ 0 < a ∧ a ≤ b ∧
      (1 + q ^ e * a).Prime ∧ N = (1 + q ^ e * a) * (1 + q ^ e * b) := by
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN.ne'
  have hd : p ∣ N := Nat.minFac_dvd N
  obtain ⟨q, e, hq, he, hz, hpr, hNr⟩ := order_obstruction hN hp hd htest hcop
  obtain ⟨m, hm⟩ := hd
  have hpm : p ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← hm, ← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hnp
  have hp1 := hp.one_lt
  have hmr : q ^ e ∣ m - 1 := by
    have hs : (p - 1) * m + (m - 1) = N - 1 := by
      rw [hm, Nat.sub_mul, one_mul]
      have : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
      omega
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpr m)).mp (hs.symm ▸ hNr)
  obtain ⟨a, ha⟩ := hpr
  obtain ⟨b, hb⟩ := hmr
  have ha0 : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ha
    omega
  have hab : a ≤ b := Nat.le_of_mul_le_mul_left (by rw [← ha, ← hb]; omega) (pow_pos hq.pos e)
  refine ⟨q, e, a, b, hq, he, hz, ha0, hab, ?_, ?_⟩
  · rwa [show 1 + q ^ e * a = p by omega]
  · rwa [show 1 + q ^ e * a = p by omega, show 1 + q ^ e * b = m by omega]

private theorem scale (k : ℕ) :
    16 * (256 * 17 ^ k + 9 * ∑ i ∈ Finset.range k, 17 ^ i) + 9 = 4105 * 17 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

def H1 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
    let N := (4105 * 17 ^ (6 * t + 3) - 9) / 16
    let L := (Finset.Icc 1 (t ^ 2)).lcm id
    17 ^ (N - 1) ≡ 1 [MOD N] ∧
      N.Coprime (17 ^ (Nat.gcd (N - 1) L) - 1)

def H2 : Prop :=
  ∃ B : ℕ, ∀ t q e a b : ℕ, B ≤ t → q.Prime → 0 < e → t ^ 2 < q ^ e →
    0 < a → a ≤ b → (1 + q ^ e * a).Prime →
    4105 * 17 ^ (6 * t + 3) ≠ 25 + 16 * q ^ e * (a + b + q ^ e * a * b)

theorem main : H1 → H2 → OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H2 := by
  rintro tests ⟨B, exclude⟩
  obtain ⟨t, ht, htst, hcop⟩ := tests B
  let N := 256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i
  have hscale : 16 * N + 9 = 4105 * 17 ^ (6 * t + 3) := scale _
  have hval : (4105 * 17 ^ (6 * t + 3) - 9) / 16 = N := by omega
  rw [hval] at htst hcop
  have hN : 1 < N := by
    have : 0 < 17 ^ (6 * t + 3) := by positivity
    omega
  refine ⟨t, ?_⟩
  change N.Prime
  by_contra hnp
  obtain ⟨q, e, a, b, hq, he, hz, ha, hab, hp, hprod⟩ := shifted_factors hN hnp htst hcop
  apply exclude t q e a b ht hq he hz ha hab hp
  rw [← hscale, hprod]
  ring

end OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1_H2_R1
