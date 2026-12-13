import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1
import Mathlib

/-!
# Step EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R1.H2.R1.H1

Parent closure of J_p. By induction on m, H_m = H_(m/p) / p + S with |S|_p <= 1: a multiple
of p contributes 1/(p*k) to H_(m/p)/p, and any other term has p-adic norm 1. Write m = p*n + r
with r < p. If p does not divide the numerator of H_n, then |H_n / p|_p >= p > |S|_p, so
|H_m|_p >= p > 1 and p cannot divide the numerator of H_m.
-/

namespace OMA.P_el_parent

variable {p : ℕ} [hp : Fact p.Prime]

theorem num_dvd_iff (q : ℚ) : (p : ℤ) ∣ q.num ↔ padicNorm p q < 1 := by
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden : padicNorm p (q.den : ℚ) ≠ 0 := by
    have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    simp [padicNorm, this, hp.out.ne_zero]
  constructor
  · intro h
    have hnd : ¬ p ∣ q.den := by
      intro hd
      have hc := q.reduced
      have ha : p ∣ q.num.natAbs := Int.natCast_dvd.mp h
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp (Nat.Coprime.coprime_dvd_left ha hc) hd
    rw [hq, padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr hnd, div_one]
    exact (padicNorm.int_lt_one_iff _).mpr h
  · intro h
    by_contra hn
    have h1 : padicNorm p (q.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hn
    rw [hq, padicNorm.div, h1] at h
    have h2 : padicNorm p (q.den : ℚ) ≤ 1 := padicNorm.of_nat _
    have h3 : 0 < padicNorm p (q.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden)
    rw [div_lt_one h3] at h
    linarith

theorem split (m : ℕ) : ∃ S : ℚ, padicNorm p S ≤ 1 ∧
    harmonic m = harmonic (m / p) / p + S := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, e⟩ := ih
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [Nat.succ_div, harmonic_succ]
    split_ifs with hd
    · refine ⟨S, hS, ?_⟩
      obtain ⟨t, ht⟩ := hd
      have hpos : 0 < p := hp.out.pos
      have htd : (m + 1) / p = t := by rw [ht]; exact Nat.mul_div_cancel_left t hpos
      have hmp : m / p + 1 = t := by
        have : (m + 1) / p = m / p + if p ∣ m + 1 then 1 else 0 := Nat.succ_div
        rw [if_pos ⟨t, ht⟩] at this
        omega
      rw [hmp, e, ht]
      have : t = m / p + 1 := hmp.symm
      rw [this, harmonic_succ]
      rw [← hmp] at ht
      push_cast
      field_simp
      ring
    · refine ⟨S + ((m + 1 : ℕ) : ℚ)⁻¹, ?_, ?_⟩
      · refine le_trans (padicNorm.nonarchimedean) (max_le hS ?_)
        refine le_of_eq ?_
        rw [inv_eq_one_div, padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff _).mpr hd, div_one]
      · rw [add_zero, e]; ring

theorem solve : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, r < p →
    p * n + r ∈ EswarathasanLevineConjecture.harmonicNumDivisibleSet p →
      n ∈ EswarathasanLevineConjecture.harmonicNumDivisibleSet p := by
  intro p hpr _ n hn r hr hm
  have : Fact p.Prime := ⟨hpr⟩
  refine ⟨hn, ?_⟩
  by_contra hnot
  have hm2 := (num_dvd_iff _).mp hm.2
  obtain ⟨S, hS, e⟩ := split (p := p) (p * n + r)
  have hq : (p * n + r) / p = n := by
    rw [Nat.mul_add_div hpr.pos, Nat.div_eq_of_lt hr, add_zero]
  rw [hq] at e
  have hH : 1 ≤ padicNorm p (harmonic n) := by
    by_contra hlt
    exact hnot ((num_dvd_iff _).mpr (lt_of_not_ge hlt))
  have hpq : (1 : ℚ) < p := by exact_mod_cast hpr.one_lt
  have hbig : padicNorm p (harmonic n / p) = padicNorm p (harmonic n) * p := by
    rw [padicNorm.div, padicNorm.padicNorm_p_of_prime, div_inv_eq_mul]
  have hgt : padicNorm p S < padicNorm p (harmonic n / p) := by
    rw [hbig]; nlinarith
  have := padicNorm.add_eq_max_of_ne (p := p) hgt.ne'
  rw [← e, max_eq_left hgt.le, hbig] at this
  rw [this] at hm2
  nlinarith

end OMA.P_el_parent

theorem OMA.solution :
    OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1.H1 :=
  OMA.P_el_parent.solve
