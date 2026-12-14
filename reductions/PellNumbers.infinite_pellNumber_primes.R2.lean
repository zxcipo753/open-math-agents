import FormalConjectures.Wikipedia.Pell
import Mathlib

/-!
# A cube-root sieve at prime indices

At an odd prime index r, a prime divisor q of the sequence value must
split in the Gaussian integers and satisfy r ∣ q-1 or r ∣ q+1. The latter
test comes from the order of the quotient of the characteristic roots.
After sieving only these progressions through the cube root, every
composite survivor is a product of two primes in the remaining band.
-/

namespace OMA.R_PellNumbers_infinite_pellNumber_primes_R2

open PellNumbers Finset

private theorem step (n : ℕ) :
    pellNumber (n+2) = 2 * pellNumber (n+1) + pellNumber n := rfl

private theorem lower (n : ℕ) : n ≤ pellNumber n := by
  induction n using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one => exact le_rfl
  | more n _ ih => rw [step]; omega

private theorem negative (k : ℕ) :
    (pellNumber (2*k) + pellNumber (2*k+1))^2 + 1 = 2 * pellNumber (2*k+1)^2 ∧
      pellNumber (2*k+1) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, step (2*k+1), step (2*k)]
    constructor
    · nlinarith [ih.1]
    · omega

private theorem roots {K : Type} [Field K] {a b : K}
    (ha : a^2 = 2*a+1) (hb : b^2 = 2*b+1) (n : ℕ) :
    a^n - b^n = (a-b) * (pellNumber n : K) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pellNumber_zero]
  | one => simp [pellNumber_one]
  | more n h₀ h₁ =>
    rw [step, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 2 * (a^(n+1) - b^(n+1)) + (a^n - b^n) := by
        rw [pow_add, pow_add b, ha, hb, pow_succ, pow_succ b]
        ring
      _ = _ := by rw [h₀, h₁]; ring

private theorem index_dvd {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hodd : q ≠ 2)
    (hd : q ∣ pellNumber r) : r ∣ q-1 ∨ r ∣ q+1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨d, hd2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by decide : 0 < 2)
  have two : (2 : K) ≠ 0 := by
    have h : ¬ q ∣ 2 := fun h => hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
    simpa using mt (CharP.cast_eq_zero_iff K q 2).mp h
  let a := 1 + d
  let b := 1 - d
  have ab : a*b = -1 := by dsimp [a,b]; linear_combination -hd2
  have nz : a*b ≠ 0 := by rw [ab]; exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨an, bn⟩ := mul_ne_zero_iff.mp nz
  have ne : a ≠ b := by
    intro e
    have eq : (2 : K)*d = 0 := by dsimp [a,b] at e; linear_combination e
    have dz := (mul_eq_zero.mp eq).resolve_left two
    exact two (by rw [← hd2, dz]; norm_num)
  have ar : a^2 = 2*a+1 := by dsimp [a]; linear_combination hd2
  have br : b^2 = 2*b+1 := by dsimp [b]; linear_combination hd2
  have eq : a^r = b^r := by
    apply sub_eq_zero.mp
    rw [roots ar br, (CharP.cast_eq_zero_iff K q _).mpr hd, mul_zero]
  have ord : orderOf (a/b) = r :=
    orderOf_eq_prime (by rw [div_pow, eq, div_self (pow_ne_zero _ bn)])
      (fun h => ne ((div_eq_one_iff_eq bn).mp h))
  have frob : (d^q)^2 = d^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hd2]
    simpa only [one_pow, one_add_one_eq_two] using add_pow_char (1 : K) 1 q
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp frob with fix | swap
  · have e : (a/b)^q = a/b := by
      dsimp [a,b]
      rw [div_pow, add_pow_char _ _ q, sub_pow_char, fix, one_pow]
    left
    rw [← ord]
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (div_ne_zero an bn)
    rw [← pow_succ, Nat.sub_add_cancel hq.pos, one_mul, e]
  · right
    rw [← ord]
    apply orderOf_dvd_of_pow_eq_one
    have e : (a/b)^q = b/a := by
      dsimp [a,b]
      rw [div_pow, add_pow_char _ _ q, sub_pow_char, swap, one_pow, sub_neg_eq_add, sub_eq_add_neg]
    rw [pow_succ, e, div_mul_div_cancel₀ an, div_self bn]

private theorem split_mod_four {q x y : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hd : q ∣ y) (hx : x^2+1 = 2*y^2) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have two : (2 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 2 := fun h => hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
    simpa using mt (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h
  have sq : (x : ZMod q)^2 = -1 := by
    have e := congrArg (fun n : ℕ => (n : ZMod q)) hx
    push_cast at e
    rw [(CharP.cast_eq_zero_iff (ZMod q) q _).mpr hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have xn : (x : ZMod q) ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0)] at sq
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) sq.symm
  by_contra bad
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two hodd
  have e := ZMod.pow_card_sub_one_eq_one xn
  rw [show q-1 = 2*(2*(q/4)+1) by omega, pow_mul, sq,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at e
  exact two (by linear_combination -e)

theorem eligible_of_dvd {r q : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hq : q.Prime) (hd : q ∣ pellNumber r) :
    q.Prime ∧ q % 4 = 1 ∧ (r ∣ q-1 ∨ r ∣ q+1) := by
  obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
  have hn := negative k
  rw [← hk] at hn
  have oddq : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  exact ⟨hq, split_mod_four hq oddq hd hn.1, index_dvd hr hq oddq hd⟩

open scoped Classical

private theorem cofactor {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (hrough : m < m.minFac^3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac*s := by
  let q := m.minFac
  let s := m / q
  have eq : m = q*s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hq : q.Prime := Nat.minFac_prime hm.ne'
  have le : q ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    rw [← eq, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hc
  refine ⟨s, ?_, le, eq⟩
  by_contra hs
  have hs2 := hq.two_le.trans le
  have small : q ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd s) (show s ∣ m from ⟨q, eq.trans (Nat.mul_comm _ _)⟩))
  have bound : q^2 ≤ s := (Nat.pow_le_pow_left small 2).trans
    (Nat.minFac_sq_le_self (by omega) hs)
  exact (not_le.mpr hrough) (calc
    q^3 = q*q^2 := by ring
    _ ≤ q*s := Nat.mul_le_mul_left q bound
    _ = m := eq.symm)

theorem product_of_composite {N r : ℕ} (hN : 2 ≤ N)
    (h : r ∈ ((Ioc (2^N) (4^N) : Finset ℕ).filter fun r => r.Prime ∧
      ∀ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ (r ∣ q-1 ∨ r ∣ q+1) →
        q^3 ≤ pellNumber r → ¬ q ∣ pellNumber r))
    (hc : ¬ (pellNumber r).Prime) : r ∈ ((Ioc (2^N) (4^N) : Finset ℕ).filter fun r => r.Prime ∧
      ∃ q s : ℕ, (q.Prime ∧ q % 4 = 1 ∧ (r ∣ q-1 ∨ r ∣ q+1)) ∧
        (s.Prime ∧ s % 4 = 1 ∧ (r ∣ s-1 ∨ r ∣ s+1)) ∧
        q ≤ s ∧ pellNumber r < q^3 ∧ pellNumber r = q*s) := by
  obtain ⟨window, hr, sieve⟩ := mem_filter.mp h
  have size := (mem_Ioc.mp window).1
  have r2 : 2 < r := lt_of_le_of_lt hN (lt_trans Nat.lt_two_pow_self size)
  have m2 : 1 < pellNumber r := lt_of_lt_of_le (by omega : 1 < r) (lower r)
  have hd := Nat.minFac_dvd (pellNumber r)
  have good := eligible_of_dvd hr r2 (Nat.minFac_prime m2.ne') hd
  have rough := lt_of_not_ge (fun small => sieve _ good small hd)
  obtain ⟨s, hs, le, eq⟩ := cofactor m2 hc rough
  have ds : s ∣ pellNumber r := ⟨_, eq.trans (Nat.mul_comm _ _)⟩
  exact mem_filter.mpr ⟨window, hr, _, s, good, eligible_of_dvd hr r2 hs ds, le, rough, eq⟩

/-- Lower sieve estimate in exponentially growing index windows. -/
def H1 : Prop := ∀ B : ℕ, ∃ N ≥ B, N <
  ((Ioc (2^N) (4^N) : Finset ℕ).filter fun r => r.Prime ∧
      ∀ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ (r ∣ q-1 ∨ r ∣ q+1) →
        q^3 ≤ pellNumber r → ¬ q ∣ pellNumber r).card

/-- Upper estimate for balanced products, including squares. -/
def H2 : Prop := ∃ B : ℕ, ∀ N ≥ B,
  ((Ioc (2^N) (4^N) : Finset ℕ).filter fun r => r.Prime ∧
      ∃ q s : ℕ, (q.Prime ∧ q % 4 = 1 ∧ (r ∣ q-1 ∨ r ∣ q+1)) ∧
        (s.Prime ∧ s % 4 = 1 ∧ (r ∣ s-1 ∨ r ∣ s+1)) ∧
        q ≤ s ∧ pellNumber r < q^3 ∧ pellNumber r = q*s).card ≤ N

theorem main : H1 → H2 → type_of% @PellNumbers.infinite_pellNumber_primes := by
  rintro many ⟨B, cap⟩
  rw [Set.infinite_coe_iff]
  intro finite
  obtain ⟨M, bound⟩ := finite.bddAbove
  obtain ⟨N, hN, large⟩ := many (max 2 (max M B))
  refine (not_le.mpr large) (le_trans (card_le_card ?_) (cap N (by omega)))
  intro r hr
  apply product_of_composite (by omega) hr
  intro prime
  have small := bound (show r ∈ {n : ℕ | Prime (pellNumber n)} from Nat.prime_iff.mp prime)
  have big := (mem_Ioc.mp (mem_filter.mp hr).1).1
  have exp : N < 2^N := Nat.lt_two_pow_self
  omega

end OMA.R_PellNumbers_infinite_pellNumber_primes_R2
