import OMAReductions.R_FactorialPrime_infinitely_many_factorial_primes_R1
import Mathlib

/-!
# A complementary factorial sieve for primes of the form n! + 1

For p = n + r + 1 prime, reflection of the last r factors of (p-1)!
turns divisibility of n! + 1 by p into the test r! = (-1)^r modulo p.
No prime at most n can occur. Sieve by these tests through the cube root,
including the endpoint. Every surviving composite is then a product of
two primes, possibly equal.

At scale 4^m the two estimates concern different counts. The first gives
a lower bound for indices passing the residue tests along unbounded scales.
The second bounds balanced products of two primes at all large scales.
Both estimates remain open. Their difference counts distinct factorial
primes since the factorial is strictly increasing on the index range.
-/

namespace OMA.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1

open Finset Filter
open scoped Classical

private lemma reflected_block (n r p : ℕ) (e : p = n + r + 1) :
    ((n + 1).ascFactorial r : ZMod p) = (-1)^r * (r.factorial : ZMod p) := by
  have hf : (1 : ℕ).ascFactorial r = r.factorial := by
    simp
  rw [← hf, Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range,
    Nat.cast_prod, Nat.cast_prod, ← prod_range_reflect (fun i => ((n + 1 + i : ℕ) : ZMod p)),
    show (-1 : ZMod p)^r = ∏ _i ∈ range r, (-1 : ZMod p) by simp,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [neg_one_mul, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    show n + 1 + (r - 1 - i) + (1 + i) = p by omega]
  exact ZMod.natCast_self p

private lemma residue_test (n r p : ℕ) (hp : p.Prime) (e : p = n + r + 1) :
    p ∣ n.factorial + 1 ↔ (r.factorial : ZMod p) = (-1)^r := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := ZMod.wilsons_lemma p
  rw [show p - 1 = n + r by omega, ← Nat.factorial_mul_ascFactorial, Nat.cast_mul,
    reflected_block n r p e] at h
  have hs : (-1 : ZMod p)^r * (-1)^r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ← eq_neg_iff_add_eq_zero]
  constructor
  · intro hd
    rw [hd, neg_one_mul, neg_inj] at h
    exact mul_left_cancel₀ (by simp : (-1 : ZMod p)^r ≠ 0) (h.trans hs.symm)
  · intro hr
    rwa [hr, hs, mul_one] at h

private lemma surviving_composite {N : ℕ} (hN : 1 < N) (h : ¬ N.Prime)
    (rough : N < N.minFac ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ N = p*q := by
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN.ne'
  obtain ⟨q, hq⟩ := Nat.minFac_dvd N
  have eq : N = p * q := hq
  have small : p ≤ q := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [← eq, ← sq]
    exact Nat.minFac_sq_le_self (by omega) h
  have upper : q < p^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [← eq, ← pow_succ']
    exact rough
  refine ⟨p, q, hp, ?_, small, upper, eq⟩
  by_contra hc
  have hq2 := hp.two_le.trans small
  have dvd : q.minFac ∣ N :=
    (Nat.minFac_dvd q).trans ⟨p, eq.trans (Nat.mul_comm _ _)⟩
  have lower : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le dvd
  exact upper.not_ge ((Nat.pow_le_pow_left lower 2).trans
    (Nat.minFac_sq_le_self (by omega) hc))

private lemma factorial_strict {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    a.factorial < b.factorial := by
  refine lt_of_lt_of_le ?_ (Nat.factorial_le hab)
  rw [Nat.factorial_succ]
  exact lt_mul_of_one_lt_left (Nat.factorial_pos a) (by omega)

/-- Lower bound for the count avoiding the complementary factorial residues. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    3 * m ≤ ((Icc 3 (4 ^ m)).filter fun n : ℕ =>
      ∀ r : ℕ, (n + r + 1).Prime → (n + r + 1)^3 ≤ n.factorial + 1 →
        (r.factorial : ZMod (n + r + 1)) ≠ (-1)^r).card

/-- Upper bound for products with the smaller prime above the cube root. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ((Icc 3 (4 ^ m)).filter fun n : ℕ =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ n.factorial + 1 = p*q).card ≤
        2 * m

theorem main : H1 → H2 → OMA.R_FactorialPrime_infinitely_many_factorial_primes_R1.H2 := by
  intro hS hT k
  obtain ⟨M, hM⟩ := eventually_atTop.1 hT
  obtain ⟨m, hm, hs⟩ := hS (max M k)
  have ht := hM m (by omega)
  let S := (Icc 3 (4 ^ m)).filter fun n : ℕ =>
    ∀ r : ℕ, (n + r + 1).Prime → (n + r + 1)^3 ≤ n.factorial + 1 →
      (r.factorial : ZMod (n + r + 1)) ≠ (-1)^r
  let T := (Icc 3 (4 ^ m)).filter fun n : ℕ =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ n.factorial + 1 = p*q
  change 3 * m ≤ S.card at hs
  change T.card ≤ 2 * m at ht
  have count : k ≤ (S \ T).card := by
    have hu := card_le_card (show S ⊆ (S \ T) ∪ T by
      intro i hi
      by_cases hx : i ∈ T
      · exact mem_union_right _ hx
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, hx⟩))
    have := hu.trans (card_union_le _ _)
    omega
  have prime (n : ℕ) (hn : n ∈ S \ T) : (n.factorial + 1).Prime := by
    obtain ⟨hnS, hnT⟩ := mem_sdiff.mp hn
    obtain ⟨hrange, avoid⟩ := mem_filter.mp hnS
    have large : 1 < n.factorial + 1 := Nat.succ_lt_succ (Nat.factorial_pos n)
    let p := (n.factorial + 1).minFac
    have hp : p.Prime := Nat.minFac_prime large.ne'
    have dvd : p ∣ n.factorial + 1 := Nat.minFac_dvd _
    have above : n < p := by
      by_contra! h
      exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos h)).mp dvd)
    have rough : n.factorial + 1 < p^3 := by
      by_contra! le
      obtain ⟨r, e⟩ : ∃ r : ℕ, p = n + r + 1 := ⟨p - n - 1, by omega⟩
      have hit := (residue_test n r p hp e).mp dvd
      rw [e] at hp le hit
      exact avoid _ hp le hit
    by_contra hc
    exact hnT (mem_filter.mpr ⟨hrange, surviving_composite large hc rough⟩)
  let f := fun n : ℕ => n.factorial + 1
  have bounds (n : ℕ) (hn : n ∈ S \ T) : 3 ≤ n ∧ n ≤ 4^m :=
    mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hn).1).1
  have inj : Set.InjOn f ↑(S \ T) := by
    intro a ha b hb eq
    have eq' := Nat.add_right_cancel (show a.factorial + 1 = b.factorial + 1 from eq)
    rcases lt_trichotomy a b with h | h | h
    · exact ((factorial_strict (bounds a ha).1 h).ne eq').elim
    · exact h
    · exact ((factorial_strict (bounds b hb).1 h).ne eq'.symm).elim
  refine ⟨(4^m : ℕ).factorial + 2, ?_⟩
  rw [← card_image_of_injOn inj, ← Set.ncard_coe_finset] at count
  apply count.trans
  apply Set.ncard_le_ncard _ ((Set.finite_Iio _).subset Set.inter_subset_right)
  intro y hy
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
  exact ⟨⟨prime n hn, n, Or.inl rfl⟩,
    Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.factorial_le (bounds n hn).2))⟩

end OMA.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1
