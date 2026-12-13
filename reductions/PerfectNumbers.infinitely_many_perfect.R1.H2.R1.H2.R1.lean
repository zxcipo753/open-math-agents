import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1

/-!
For each odd prime exponent p write M = 2^p - 1.
Sieve to the cube root of M. A composite survivor has two distinct prime
factors, both giving the same multiplicative order of 2. The smaller factor
therefore records the exponent without ambiguity.

The two estimates below are open. They compare counts on the exponent interval
(2^X, 4^X] at a common linear threshold. The second counts prime moduli by
order, without testing primality of M or of a prescribed quotient of M.
-/

namespace OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1

open Finset

private def block (X : ℕ) := Ioc (2 ^ X) (2 ^ (2 * X) : ℕ)

private def rough (X : ℕ) :=
  (block X).filter fun p => p.Prime ∧ Odd p ∧ mersenne p < (mersenne p).minFac ^ 3

private noncomputable def period (q : ℕ) := orderOf (2 : ZMod q)

-- In the order count the second modulus can range freely below M.
-- The product cutoff excludes pairs accounting for at most half of M.
private noncomputable def collisions (X : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ (2 ^ (2 * X)))).filter fun q =>
    let p := period q
    q.Prime ∧ p ∈ block X ∧ p.Prime ∧ Odd p ∧ mersenne p < q ^ 3 ∧
      ∃ r : ℕ, r.Prime ∧ q < r ∧ r < mersenne p ∧ period r = p ∧ mersenne p < 2 * (q * r)

private theorem period_of_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ mersenne p) : period q = p := by
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr hd
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  apply (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hz))).resolve_left
  intro he
  have h := orderOf_eq_one_iff.mp he
  exact one_ne_zero (α := ZMod q) (by linear_combination h)

private theorem distinct_factors {p q : ℕ} (hp : p.Prime) : mersenne p ≠ q * q := by
  have hfour : 4 ∣ 2 ^ p := pow_dvd_pow 2 hp.two_le
  have hmod : mersenne p % 4 = 3 := by
    unfold mersenne
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  intro he
  rw [he, Nat.mul_mod] at hmod
  have ht := Nat.mod_lt q (by decide : 0 < 4)
  interval_cases q % 4 <;> norm_num at hmod

private theorem two_factors {m : ℕ} (hm : 1 < m) (hn : ¬ m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ r : ℕ, r.Prime ∧ m.minFac ≤ r ∧ r < m ∧ m = m.minFac * r := by
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm.ne'
  obtain ⟨r, he⟩ : q ∣ m := Nat.minFac_dvd _
  have hr : 1 < r := by
    have hs : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hn
    rw [he, sq] at hs
    exact hq.one_lt.trans_le (Nat.le_of_mul_le_mul_left hs hq.pos)
  have hlt : r < m := by
    rw [he]
    exact lt_mul_of_one_lt_left (by omega) hq.one_lt
  have hmin : q ≤ r.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hr.ne').two_le
      (dvd_trans (Nat.minFac_dvd r) (dvd_of_mul_left_eq q he.symm))
  refine ⟨r, ?_, hmin.trans (Nat.minFac_le (by omega)), hlt, he⟩
  by_contra hnr
  have hs := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hnr)
  exact hrough.not_ge (calc
    q ^ 3 = q * q ^ 2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left _ hs
    _ = m := he.symm)

-- Recover the original exponent from its least factor. This gives the
-- injection needed for the count even across different exponents.
private theorem record {X p : ℕ} (h : p ∈ rough X) (hn : ¬ (mersenne p).Prime) :
    (mersenne p).minFac ∈ collisions X ∧ period (mersenne p).minFac = p := by
  classical
  obtain ⟨hb, hp, ho, hs⟩ := mem_filter.mp h
  have hm : 1 < mersenne p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
    unfold mersenne
    omega
  let q := (mersenne p).minFac
  have hq : q.Prime := Nat.minFac_prime hm.ne'
  have ht : period q = p := period_of_factor hp hq (Nat.minFac_dvd _)
  obtain ⟨r, hr, hle, hlt, he⟩ := two_factors hm hn hs
  have hqr : q < r := hle.lt_of_ne fun e => distinct_factors hp (he.trans (by rw [e]))
  have htr : period r = p := period_of_factor hp hr (dvd_of_mul_left_eq q he.symm)
  have hbound : q < 2 ^ (2 ^ (2 * X)) := by
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Ioc.mp hb).2
    unfold mersenne at hlt
    omega
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hbound, ?_⟩, ht⟩
  dsimp only
  rw [ht]
  exact ⟨hq, hb, hp, ho, hs, r, hr, hqr, hlt, htr, by omega⟩

/-- Arbitrarily late blocks with more than 2X survivors of the cube root sieve. -/
def H1 : Prop := ∀ B : ℕ, ∃ X ≥ B, 2 * X < (rough X).card

/-- An eventual upper bound for smaller prime moduli in pairs with equal order. -/
def H2 : Prop := ∃ B : ℕ, ∀ X ≥ B, (collisions X).card ≤ 2 * X

theorem main : H1 → H2 → OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1.H2 := by
  rintro h₁ ⟨B, h₂⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨X, hx, hc⟩ := h₁ (max B N)
  have hex : ∃ p ∈ rough X, (mersenne p).Prime := by
    by_contra! hall
    have hsub : rough X ⊆ (collisions X).image period := by
      intro p hp
      exact mem_image.mpr ⟨_, record hp (hall p hp)⟩
    exact hc.not_ge ((card_le_card hsub).trans (card_image_le.trans (h₂ X (by omega))))
  obtain ⟨p, hp, hm⟩ := hex
  obtain ⟨hb, hprime, ho, -⟩ := mem_filter.mp hp
  have hgt := (mem_Ioc.mp hb).1
  have hxpow : X < 2 ^ X := Nat.lt_two_pow_self
  refine ⟨p, ⟨hprime, ho, ?_⟩, by omega⟩
  intro q hq hsq _ _ hd
  have he := (Nat.prime_dvd_prime_iff_eq hq hm).mp hd
  rw [← he] at hsq
  exact (lt_mul_of_one_lt_left hq.pos hq.one_lt).not_ge hsq

end OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1
