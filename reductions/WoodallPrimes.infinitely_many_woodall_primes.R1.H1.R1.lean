import OMAReductions.R_WoodallPrimes_infinitely_many_woodall_primes_R1
import Mathlib

/-!
# A trace criterion for prime indices

For W = p * 2^p - 1, start at the p-th trace of the unit 2 + √3 and iterate
t ↦ t² - 2. We ask for infinitely many returns to 2 modulo W at step p,
and only finitely many at step p - 1.

A return at p without a return at p - 1 forces primality. Factoring the
last step produces a prime divisor q of W with trace -2 at p - 1, even
when W has repeated prime factors. The p-th power of the unit then has
order 2^p in characteristic q. Hence q is ±1 modulo 2^p. Its complementary
factor has the opposite sign, so the two factors cannot both exceed one.
-/

namespace OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1_H1_R1

private lemma seed_eq {K : Type} [Field K] {a b : K}
    (hs : a + b = 4) (hm : a * b = 1) (n : ℕ) :
    (((Nat.rec (motive := fun _ => ℤ × ℤ) (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1)) n).1 : ℤ) : K) = a ^ n + b ^ n := by
  let v : ℕ → ℤ × ℤ := Nat.rec (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1))
  change ((v n).1 : K) = _
  induction n using Nat.twoStepInduction with
  | zero => norm_num [v]
  | one => simpa [v] using hs.symm
  | more n ih ih' =>
    rw [show (v (n + 2)).1 = 4 * (v (n + 1)).1 - (v n).1 by rfl, Int.cast_sub, Int.cast_mul, ih, ih']
    norm_num
    rw [← hs, pow_succ a (n + 1), pow_succ b (n + 1), pow_succ a n, pow_succ b n]
    linear_combination (a ^ n + b ^ n) * hm

private lemma trace_eq {K : Type} [Field K] {a b : K}
    (hs : a + b = 4) (hm : a * b = 1) (p k : ℕ) :
    let seed := (Nat.rec (motive := fun _ => ℤ × ℤ) (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1)) p).1
    (((fun t : ℤ => t ^ 2 - 2)^[k] seed : ℤ) : K) = (a ^ p) ^ (2 ^ k) + (b ^ p) ^ (2 ^ k) := by
  intro seed
  induction k with
  | zero => simpa [seed] using seed_eq hs hm p
  | succ k ih =>
    have h : (a ^ p) ^ (2 ^ k) * (b ^ p) ^ (2 ^ k) = 1 := by
      rw [← mul_pow, ← mul_pow, hm, one_pow, one_pow]
    rw [Function.iterate_succ_apply']
    rw [Int.cast_sub, Int.cast_pow, ih, pow_succ 2 k, pow_mul, pow_mul]
    norm_num
    linear_combination 2 * h

private lemma trace_order {K : Type} [Field K] {a b : K} (hm : a * b = 1)
    (hodd : (2 : K) ≠ 0) {n : ℕ} (ht : a ^ (2 ^ n) + b ^ (2 ^ n) = -2) :
    orderOf a = 2 ^ (n + 1) := by
  have h : a ^ (2 ^ n) * b ^ (2 ^ n) = 1 := by rw [← mul_pow, hm, one_pow]
  have e : a ^ (2 ^ n) = -1 := by
    have hz : (a ^ (2 ^ n) + 1) ^ 2 = 0 := by
      linear_combination a ^ (2 ^ n) * ht - h
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hz)
  apply orderOf_eq_prime_pow
  · rw [e]
    intro h1
    apply hodd
    linear_combination -h1
  · rw [pow_succ, pow_mul, e]
    norm_num

private lemma divisor_class {p n q : ℕ} (hq : q.Prime) (hne : q ≠ 2)
    (ht : (q : ℤ) ∣ (fun t : ℤ => t ^ 2 - 2)^[n]
      (Nat.rec (motive := fun _ => ℤ × ℤ) (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1)) p).1 + 2) :
    2 ^ (n + 1) ∣ q - 1 ∨ 2 ^ (n + 1) ∣ q + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  have hodd : (2 : K) ≠ 0 := by
    have h2 : ¬ q ∣ 2 := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    simpa using mt (CharP.cast_eq_zero_iff K q 2).mp h2
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 : K) (n := 2) (by decide)
  let a := 2 + s
  let b := 2 - s
  have hab : a * b = 1 := by
    dsimp [a, b]
    linear_combination -hs
  let seed := (Nat.rec (motive := fun _ => ℤ × ℤ) (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1)) p).1
  have ht' : (((fun t : ℤ => t ^ 2 - 2)^[n] seed : ℤ) : K) + 2 = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr ht
    have hh := congrArg (algebraMap (ZMod q) K) hz
    simpa only [map_add, map_ofNat, map_intCast, map_zero, Int.cast_add, Int.cast_ofNat] using hh
  rw [trace_eq (show a + b = 4 by dsimp [a, b]; ring) hab p n] at ht'
  have ho := trace_order (show a ^ p * b ^ p = 1 by rw [← mul_pow, hab, one_pow])
    hodd (eq_neg_of_add_eq_zero_left ht')
  have hs' : (s ^ q) ^ 2 = s ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hs]
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (ZMod q) K) (ZMod.pow_card (3 : ZMod q))
  have htwo : (2 : K) ^ q = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg (algebraMap (ZMod q) K) (ZMod.pow_card (2 : ZMod q))
  have ha : (a ^ p) ^ q = (2 + s ^ q) ^ p := by
    rw [← pow_mul, mul_comm, pow_mul, show a = 2 + s from rfl, add_pow_char, htwo]
  rw [← ho]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs' with he | he
  · left
    rw [he] at ha
    apply orderOf_dvd_of_pow_eq_one
    have hne' := pow_ne_zero p (left_ne_zero_of_mul_eq_one hab)
    rw [pow_sub₀ _ hne' hq.one_lt.le, ha, pow_one]
    exact mul_inv_cancel₀ hne'
  · right
    rw [he, ← sub_eq_add_neg] at ha
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, ha, mul_comm]
    change a ^ p * b ^ p = 1
    rw [← mul_pow, hab, one_pow]

private lemma factor_size {p m q : ℕ} (hp : 2 ≤ p) (hm : p + 2 ≤ m)
    (hq : q.Prime) (hd : q ∣ p * m - 1) (hc : m ∣ q - 1 ∨ m ∣ q + 1) :
    (p * m - 1).Prime := by
  obtain ⟨k, hk⟩ := hd
  have hq2 := hq.two_le
  have hpm : 2 ≤ p * m := by nlinarith
  have he : q * k + 1 = p * m := by omega
  have hk1 : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at he
    omega
  have hmk : m ∣ q * k + 1 := by rw [he]; exact dvd_mul_left _ _
  by_cases hk' : k = 1
  · rwa [hk, hk', mul_one]
  have hb : m ≤ q + 1 ∧ m ≤ k + 1 := by
    rcases hc with h | h
    · have hsub := Nat.dvd_sub hmk (dvd_mul_of_dvd_left h k)
      rw [Nat.sub_mul, one_mul, show q * k + 1 - (q * k - k) = k + 1 by
        have : k ≤ q * k := by nlinarith
        omega] at hsub
      exact ⟨(Nat.le_of_dvd (by omega : 0 < q - 1) h).trans (by omega),
        Nat.le_of_dvd (by omega) hsub⟩
    · have hsub := Nat.dvd_sub (dvd_mul_of_dvd_left h k) hmk
      rw [add_mul, one_mul, show q * k + k - (q * k + 1) = k - 1 by omega] at hsub
      exact ⟨Nat.le_of_dvd (by omega) h,
        (Nat.le_of_dvd (by omega : 0 < k - 1) hsub).trans (by omega)⟩
  obtain ⟨hbq, hbk⟩ := hb
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  nlinarith [Nat.mul_le_mul (show u ≤ q by omega) (show u ≤ k by omega)]

/-- The terminal congruence with a failed penultimate congruence certifies primality. -/
theorem prime_of_trace {p : ℕ} (hp : 2 ≤ p) :
    let seed := (Nat.rec (motive := fun _ => ℤ × ℤ) (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1)) p).1
    let f := fun t : ℤ => t ^ 2 - 2
    (↑(p * 2 ^ p - 1 : ℕ) : ℤ) ∣ f^[p] seed - 2 →
    ¬ (↑(p * 2 ^ p - 1 : ℕ) : ℤ) ∣ f^[p - 1] seed - 2 →
    (p * 2 ^ p - 1).Prime := by
  intro seed f hlast hearly
  let w := p * 2 ^ p - 1
  let t := f^[p - 1] seed
  have ht : f^[p] seed = t ^ 2 - 2 := by
    change f^[p] seed = f (f^[p - 1] seed)
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
    rw [Function.iterate_succ_apply']
  have hprod : (w : ℤ) ∣ (t - 2) * (t + 2) := by
    rw [ht, show t ^ 2 - 2 - 2 = (t - 2) * (t + 2) by ring] at hlast
    exact hlast
  rw [Int.natCast_dvd, Int.natAbs_mul] at hprod
  have hnc : ¬ w.Coprime (t + 2).natAbs := by
    intro hc
    exact hearly (Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_right hprod))
  obtain ⟨q, hq, hqw, hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpow : p + 2 ≤ 2 ^ p := by
    have h := Nat.lt_two_pow_self (n := p - 1)
    have he : 2 ^ p = 2 ^ (p - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by omega)]
    omega
  have hne : q ≠ 2 := by
    intro heq
    have h2 : 2 ∣ p * 2 ^ p := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rw [heq] at hqw
    dsimp [w] at hqw
    have : 0 < p * 2 ^ p := by positivity
    omega
  have hc := divisor_class (p := p) (n := p - 1) hq hne (Int.natCast_dvd.mpr hqt)
  rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at hc
  exact factor_size hp hpow hq hqw hc

/-- Infinitely many terminal congruences. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧
    let seed := (Nat.rec (motive := fun _ => ℤ × ℤ) (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1)) p).1
    (↑(p * 2 ^ p - 1 : ℕ) : ℤ) ∣ (fun t : ℤ => t ^ 2 - 2)^[p] seed - 2}

/-- Only finitely many congruences one doubling earlier. -/
def H2 : Prop :=
  Set.Finite {p : ℕ | p.Prime ∧
    let seed := (Nat.rec (motive := fun _ => ℤ × ℤ) (2, 4) (fun _ u => (u.2, 4 * u.2 - u.1)) p).1
    (↑(p * 2 ^ p - 1 : ℕ) : ℤ) ∣ (fun t : ℤ => t ^ 2 - 2)^[p - 1] seed - 2}

theorem main : H1 → H2 → OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1.H1 := by
  intro hl he
  apply Set.Infinite.mono _ (Set.Infinite.sdiff hl he)
  rintro p ⟨⟨hp, hlast⟩, hn⟩
  exact ⟨hp, prime_of_trace hp.two_le hlast (fun h => hn ⟨hp, h⟩)⟩

end OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1_H1_R1
