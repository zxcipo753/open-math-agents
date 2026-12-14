import OMAReductions.R_Mersenne_infinitely_many_mersenne_primes_R1
import Mathlib

/-!
# Sifting exponents and counting factors of prescribed order

For prime p at least three, each prime factor of 2^p - 1 has order
exactly p for the base two. Exclude witnesses of that order up to
the cube root. A composite survivor has precisely two prime factors,
one in each of the classes 1 and 7 modulo eight. The factor in class
1 recovers p by its order, so the upper estimate counts individual
primes without multiplicity. Both counting estimates remain open.
-/

open Finset

namespace OMA.R_Mersenne_infinitely_many_mersenne_primes_R1_H2_R1

noncomputable section

private def idx (q : ℕ) := orderOf (2 : ZMod q)

private def sift (K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 3 (2 ^ K)).filter fun p => p.Prime ∧
    ∀ q : ℕ, q.Prime → q ^ 3 ≤ mersenne p → idx q ≠ p

private def factors (K B : ℕ) : Finset ℕ := by
  classical
  exact (range B).filter fun q =>
    let p := idx q
    let r := mersenne p / q
    q.Prime ∧ q % 8 = 1 ∧ 3 ≤ p ∧ p ≤ 2 ^ K ∧ p.Prime ∧
      mersenne p < q ^ 3 ∧ r.Prime ∧ mersenne p < r ^ 3

private theorem divisor_data {p q : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hq : q.Prime) (hd : q ∣ mersenne p) :
    idx q = p ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr hd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
    rw [hz, zero_pow (by omega : p ≠ 0)] at hpow
    exact zero_ne_one hpow
  constructor
  · rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with he | he
    · have h := pow_orderOf_eq_one (2 : ZMod q)
      rw [he, pow_one] at h
      exact False.elim (one_ne_zero (α := ZMod q) (by linear_combination h))
    · exact he
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    apply (ZMod.exists_sq_eq_two_iff hq2).mp
    refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
    rw [← pow_add, show k + 1 + (k + 1) = p + 1 by omega, pow_succ, hpow, one_mul]

private theorem two_factors {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hs : ∀ q : ℕ, q.Prime → q ∣ m → m < q ^ 3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r := by
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd m
  change m = q * r at hr
  have hr1 : 1 < r := by
    by_contra! h
    interval_cases r
    · simp at hr
      omega
    · rw [mul_one] at hr
      exact hc (hr.symm ▸ hq)
  refine ⟨q, r, hq, ?_, hr⟩
  by_contra hn
  have hle : q ≤ r.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd r) (dvd_of_mul_left_eq q hr.symm))
  have hsquare := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  apply (hs q hq (Nat.minFac_dvd m)).not_ge
  rw [hr, pow_succ' q 2]
  exact Nat.mul_le_mul_left q hsquare

private theorem charge {K p : ℕ} (hp : p ∈ sift K) (hc : ¬(mersenne p).Prime) :
    p ∈ (factors K (2 ^ (2 ^ K))).image idx := by
  classical
  obtain ⟨hb, hprime, hs⟩ := mem_filter.mp hp
  obtain ⟨h3, hK⟩ := mem_Icc.mp hb
  have h8 : 8 ∣ 2 ^ p := pow_dvd_pow 2 h3
  have hm : mersenne p % 8 = 7 := by
    have hz := Nat.mod_eq_zero_of_dvd h8
    have ht := Nat.one_le_two_pow (n := p)
    change (2 ^ p - 1) % 8 = 7
    omega
  have rough (q : ℕ) (hq : q.Prime) (hd : q ∣ mersenne p) : mersenne p < q ^ 3 :=
    lt_of_not_ge fun hle => hs q hq hle (divisor_data hprime h3 hq hd).1
  obtain ⟨q, r, hq, hr, hqr⟩ := two_factors (by omega) hc rough
  have select (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : mersenne p = a * b)
      (ha8 : a % 8 = 1) : p ∈ (factors K (2 ^ (2 ^ K))).image idx := by
    have da : a ∣ mersenne p := ⟨b, hab⟩
    have db : b ∣ mersenne p := ⟨a, hab.trans (mul_comm _ _)⟩
    have hi := (divisor_data hprime h3 ha da).1
    have haB : a < 2 ^ (2 ^ K) := by
      have hle := Nat.le_of_dvd (mersenne_pos.mpr (by omega : 0 < p)) da
      have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hK
      change a ≤ 2 ^ p - 1 at hle
      have := ha.two_le
      omega
    refine mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr haB, ?_⟩, hi⟩
    dsimp only
    rw [hi, Nat.div_eq_of_eq_mul_right ha.pos hab]
    exact ⟨ha, ha8, h3, hK, hprime, rough a ha da, hb, rough b hb db⟩
  rcases (divisor_data hprime h3 hq ⟨r, hqr⟩).2 with hq1 | hq7
  · exact select q r hq hr hqr hq1
  rcases (divisor_data hprime h3 hr ⟨q, hqr.trans (mul_comm _ _)⟩).2 with hr1 | hr7
  · exact select r q hr hq (hqr.trans (mul_comm _ _)) hr1
  rw [hqr, Nat.mul_mod, hq7, hr7] at hm
  contradiction

private theorem test_of_prime {p : ℕ} (h3 : 3 ≤ p) (hp : (mersenne p).Prime) :
    ((2 : ℤ) ^ p - 1) ∣ ((fun x : ℤ => x ^ 2 - 2)^[p - 2] 4) := by
  have hi (k : ℕ) : (fun x : ℤ => x ^ 2 - 2)^[k] 4 = LucasLehmer.s k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
  have ht := lucas_lehmer_necessity (j + 2) h3 hp
  change LucasLehmer.sZMod (j + 2) (j + 2 - 2) = 0 at ht
  rw [LucasLehmer.sZMod_eq_s, ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
  have he : (mersenne (j + 2) : ℤ) = (2 : ℤ) ^ (j + 2) - 1 := by
    change ((2 ^ (j + 2) - 1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hi, ← he]
  exact ht

/-- A lower bound for exponents surviving the small prime sieve along a cofinal sequence. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ 2 * K ≤ (sift K).card

/-- An upper bound for primes in the class 1 with prime complementary factor. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ K : ℕ, L ≤ K → ∀ B : ℕ, 2 * (factors K B).card ≤ 3 * K

theorem main : H1 → H2 → OMA.R_Mersenne_infinitely_many_mersenne_primes_R1.H2 := by
  classical
  intro h1 h2 N
  obtain ⟨L, hL⟩ := h2
  obtain ⟨K, hK, hsize⟩ := h1 (max L (2 * N + 1))
  let A := factors K (2 ^ (2 ^ K))
  have hA : 2 * A.card ≤ 3 * K := hL K (by omega) _
  by_contra h
  have hsub : sift K ⊆ range N ∪ A.image idx := by
    intro p hp
    by_cases hlt : p < N
    · exact mem_union_left _ (mem_range.mpr hlt)
    have h3 := (mem_Icc.mp (mem_filter.mp hp).1).1
    exact mem_union_right _ (charge hp (fun hm => h ⟨p, by omega, test_of_prime h3 hm⟩))
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hle
  have him : (A.image idx).card ≤ A.card := card_image_le
  omega

end

end OMA.R_Mersenne_infinitely_many_mersenne_primes_R1_H2_R1
