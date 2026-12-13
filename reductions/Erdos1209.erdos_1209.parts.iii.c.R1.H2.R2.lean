import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1
import Mathlib

/-!
# Bounded shifts and a common exponent for two prime factors

A cube-root sieve leaves at most two prime factors. For a fixed positive shift
the term eventually lies strictly between consecutive squares. If a surviving
product p q passes the base-two congruence, the exponent can be shortened from
p q - 1 to gcd (p - 1) (q - 1) simultaneously at both primes. This common
exponent must exceed 2^k, since the product divides two to that power minus one.
-/

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1_H2_R2

/-- Arbitrarily late bounded shifts survive the cube-root sieve and base-two test. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, ∃ k n : ℕ, K ≤ k ∧ 0 < n ∧ n ≤ B ∧
    let m := n + 2 ^ (2 ^ k)
    m < m.minFac ^ 3 ∧ 2 ^ (m - 1) ≡ 1 [MOD m]

/-- For each fixed positive shift, only bounded indices support a balanced
prime pair with a large common exponent giving residue one. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → q < p ^ 2 → p * q = (n + 2 ^ (2 ^ k)) →
      let d := Nat.gcd (p - 1) (q - 1)
      2 ^ k < d → ¬ 2 ^ d ≡ 1 [MOD p * q]

lemma between_squares {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) (t : ℕ) :
    t ^ 2 ≠ (n + 2 ^ (2 ^ k)) := by
  cases k with
  | zero => omega
  | succ j =>
    let a : ℕ := 2 ^ (2 ^ j)
    have ha : n ≤ a := by
      have h₁ : j < 2 ^ j := Nat.lt_two_pow_self
      have h₂ : 2 ^ j < a := Nat.lt_two_pow_self
      omega
    have he : n + 2 ^ (2 ^ (j + 1)) = n + a ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [he]
    rcases le_or_gt t a with h | h
    · have := Nat.pow_le_pow_left h 2
      omega
    · have := Nat.pow_le_pow_left (show a + 1 ≤ t from h) 2
      nlinarith

lemma factor_pair {m : ℕ} (hm : 2 ≤ m) (hr : m < m.minFac ^ 3)
    (hs : ∀ t : ℕ, t ^ 2 ≠ m) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < p ^ 2 ∧ p * q = m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, he⟩ : p ∣ m := Nat.minFac_dvd m
  have hq : 2 ≤ q := by
    have hlt : p < m := (Nat.not_prime_iff_minFac_lt hm).mp hc
    by_contra! h
    have := Nat.mul_le_mul_left p (show q ≤ 1 by omega)
    omega
  have hbound : q < p ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← he, ← pow_succ']
    exact hr
  have hmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd q).trans (he.symm ▸ dvd_mul_left q p : q ∣ m))
  have hprime : q.Prime := by
    by_contra h
    exact (not_le_of_gt hbound)
      ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) h))
  have hle := hmin.trans (Nat.minFac_le (show 0 < q by omega))
  refine ⟨p, q, hp, hprime, lt_of_le_of_ne hle ?_, hbound, he.symm⟩
  intro e
  exact hs p (by rw [sq, he, ← e])

lemma shorten {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : 0 < q)
    (h : 2 ^ (p * q - 1) ≡ 1 [MOD p * q]) :
    2 ^ Nat.gcd (p - 1) (q - 1) ≡ 1 [MOD p] := by
  have hcop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp2)).symm
  have hd (a : ℕ) (ha : 2 ^ a ≡ 1 [MOD p]) : orderOf (2 : ZMod p) ∣ a := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
  have h₁ := hd _ (Nat.ModEq.pow_card_sub_one_eq_one hp hcop)
  have h₂ := hd _ (h.of_dvd (dvd_mul_right p q))
  have he : p * q - 1 = (p - 1) * q + (q - 1) := by
    rw [Nat.sub_mul, one_mul]
    have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    omega
  rw [he] at h₂
  have h₃ := (Nat.dvd_add_right (dvd_mul_of_dvd_left h₁ q)).mp h₂
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  obtain ⟨t, ht⟩ := Nat.dvd_gcd h₁ h₃
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ht, pow_mul, pow_orderOf_eq_one, one_pow]

lemma big_term {n k : ℕ} (hk : 2 ≤ k) : 16 ≤ (n + 2 ^ (2 ^ k)) := by
  have h : 2 ^ (2 ^ 2) ≤ 2 ^ (2 ^ k) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk)
  omega

lemma certify (h₂ : H2) (n : ℕ) (hn : 0 < n) :
    ∃ K : ℕ, ∀ k ≥ K, (n + 2 ^ (2 ^ k)) < (n + 2 ^ (2 ^ k)).minFac ^ 3 →
      2 ^ ((n + 2 ^ (2 ^ k)) - 1) ≡ 1 [MOD (n + 2 ^ (2 ^ k))] → (n + 2 ^ (2 ^ k)).Prime := by
  obtain ⟨K, hK⟩ := h₂ n hn
  refine ⟨max K (max n 2), ?_⟩
  intro k hk hr htest
  have hm : 16 ≤ (n + 2 ^ (2 ^ k)) := big_term (by omega)
  by_contra hc
  obtain ⟨p, q, hp, hq, hpq, hbal, he⟩ :=
    factor_pair (by omega : 2 ≤ (n + 2 ^ (2 ^ k))) hr (between_squares hn (by omega)) hc
  have hp2 : 2 < p := by
    by_contra! h
    have hq4 := hbal.trans_le (Nat.pow_le_pow_left h 2)
    have := Nat.mul_le_mul h (show q ≤ 4 by omega)
    omega
  rw [← he] at htest
  let d := Nat.gcd (p - 1) (q - 1)
  have hd : 2 ^ d ≡ 1 [MOD p * q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq.ne)).mp
    refine ⟨shorten hp hp2 hq.pos htest, ?_⟩
    dsimp [d]
    rw [Nat.gcd_comm]
    rw [mul_comm] at htest
    exact shorten hq (by omega) hp.pos htest
  apply hK k (by omega) p q hp hq hpq hbal he _ hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have htwo : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hdpos
  have hsize := Nat.le_of_dvd (show 0 < 2 ^ d - 1 by omega) hd.symm.dvd'
  by_contra! h
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
  change p * q ≤ 2 ^ d - 1 at hsize
  change 2 ^ d ≤ 2 ^ (2 ^ k) at hle
  clear htest hd
  omega

lemma recurring (h₁ : H1) (h₂ : H2) :
    ∃ n : ℕ, 0 < n ∧ ∀ K : ℕ, ∃ k ≥ K, (n + 2 ^ (2 ^ k)).Prime := by
  obtain ⟨B, hB⟩ := h₁
  by_contra! h
  have hfin : (⋃ n ∈ Set.Icc 1 B, {k : ℕ | (n + 2 ^ (2 ^ k)) < (n + 2 ^ (2 ^ k)).minFac ^ 3 ∧
      2 ^ ((n + 2 ^ (2 ^ k)) - 1) ≡ 1 [MOD (n + 2 ^ (2 ^ k))]}).Finite := by
    apply (Set.finite_Icc 1 B).biUnion
    intro n hn
    obtain ⟨M, hM⟩ := h n hn.1
    obtain ⟨N, hN⟩ := certify h₂ n hn.1
    apply (Set.finite_Iic (max M N)).subset
    rintro k ⟨hr, ht⟩
    change k ≤ max M N
    by_contra! hh
    exact hM k (by omega) (hN k (by omega) hr ht)
  obtain ⟨L, hL⟩ := hfin.bddAbove
  obtain ⟨k, n, hk, hn, hnB, hr, ht⟩ := hB (L + 1)
  have : k ≤ L := hL (Set.mem_biUnion (by exact ⟨hn, hnB⟩ : n ∈ Set.Icc 1 B) ⟨hr, ht⟩)
  omega

lemma residues {n k : ℕ} (hk : 2 ≤ k) (hp : (n + 2 ^ (2 ^ k)).Prime) :
    n % 2 = 1 ∧ n % 3 ≠ 2 ∧ n % 5 ≠ 4 := by
  have hmod (j : ℕ) : 2 ^ 2 ^ (j + 2) % 30 = 16 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, pow_mul, sq, Nat.mul_mod, ih]
  have hm : 16 ≤ (n + 2 ^ (2 ^ k)) := big_term hk
  have h (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 5) : (n + 2 ^ (2 ^ k)) % r ≠ 0 := by
    intro e
    have := (Nat.prime_def_lt.mp hp).2 r (by omega) (Nat.dvd_of_mod_eq_zero e)
    omega
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h30 := hmod (k - 2)
  rw [Nat.sub_add_cancel hk] at h30
  omega

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1.H2 := by
  intro h₁ h₂
  obtain ⟨n, _, hn⟩ := recurring h₁ h₂
  obtain ⟨k, hk, hp⟩ := hn 2
  obtain ⟨h2, h3, h5⟩ := residues hk hp
  refine ⟨n, h2, h3, h5, ?_⟩
  intro K
  obtain ⟨j, hj, hprime⟩ := hn (max K 2)
  refine ⟨j, hj, ?_⟩
  intro p _ hp7 hs hd
  have hlt : p < n + 2 ^ (2 ^ j) := lt_of_lt_of_le (by nlinarith : p < p ^ 2) hs
  have := (Nat.prime_def_lt.mp hprime).2 p hlt hd
  omega

end OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1_H2_R2
