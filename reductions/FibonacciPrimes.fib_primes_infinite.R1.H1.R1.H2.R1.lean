import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1

/-!
# A one-sided congruence obstruction for rough Fibonacci numbers

At indices congruent to 5 modulo 12 the value is 5 modulo 8, so it cannot
be a square. Sieving through the cube root leaves only primes and products
of two distinct primes of comparable size. The recurrence forces both
factors into the class 1 modulo 4. For the larger factor r the base-two
test then shortens from exponent F_p to the smaller prime q.

The two inputs concern the supply of sifted values passing the test and
the rarity of the resulting one-sided congruence, respectively. The latter
does not require the reciprocal congruence modulo q.
-/

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1

private lemma residue (t : ℕ) :
    ((Nat.fib (12 * t + 5) : ZMod 8) = 5) ∧
    ((Nat.fib (12 * t + 6) : ZMod 8) = 0) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 12 * (t + 1) + 5 = 11 + (12 * t + 5) + 1 by omega,
      show 12 * (t + 1) + 6 = 12 + (12 * t + 5) + 1 by omega,
      Nat.fib_add 11, Nat.fib_add 12]
    push_cast
    rw [ih.1, ih.2]
    decide

private lemma nonsquare {p : ℕ} (hp : p % 12 = 5) (q : ℕ) : p.fib ≠ q * q := by
  have h := (residue (p / 12)).1
  rw [show 12 * (p / 12) + 5 = p by omega] at h
  intro he
  rw [he, Nat.cast_mul] at h
  exact (by decide : ∀ x : ZMod 8, x * x ≠ 5) q h

private lemma determinant (r n : ℕ) :
    (Nat.fib (n + 1) : ZMod r) ^ 2 =
      (n.fib : ZMod r) * Nat.fib (n + 2) + (-1 : ZMod r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two (n := n + 1), Nat.cast_add, pow_succ (-1 : ZMod r)]
    rw [Nat.fib_add_two (n := n), Nat.cast_add] at ih ⊢
    linear_combination -ih

private lemma factor_class {p r : ℕ} (hp : Odd p) (hr : r.Prime)
    (hne : r ≠ 2) (hd : r ∣ p.fib) : r % 4 = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have h := determinant r p
  rw [(ZMod.natCast_eq_zero_iff _ _).2 hd, zero_mul, zero_add,
    hp.neg_one_pow, pow_two] at h
  have hs : IsSquare (-1 : ZMod r) := ⟨_, h.symm⟩
  have := ZMod.exists_sq_eq_neg_one_iff.mp hs
  have := hr.eq_two_or_odd.resolve_left hne
  omega

private lemma split_rough {n : ℕ} (hn : 8 ≤ n) (hc : ¬ n.Prime)
    (hs : ∀ d : ℕ, d.Prime → d ^ 3 ≤ n → ¬ d ∣ n)
    (hns : ∀ q : ℕ, n ≠ q * q) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 2 < q ∧ q < r ∧ r < q ^ 2 ∧ n = q * r := by
  let q := n.minFac
  let r := n / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd n
  have he : n = q * r := (Nat.mul_div_cancel' hd).symm
  have hcube : n < q ^ 3 := lt_of_not_ge fun h => hs q hq h hd
  have htwo : 2 < q := by
    by_contra! h
    have : q = 2 := le_antisymm h hq.two_le
    rw [this] at hcube
    omega
  have hqr : q < r := by
    have hsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
    rw [he, pow_two] at hsq
    exact lt_of_le_of_ne (le_of_mul_le_mul_left hsq hq.pos)
      (fun e => hns q (by rw [he, ← e]))
  have hrq : r < q ^ 2 := by
    rw [he, pow_succ'] at hcube
    exact lt_of_mul_lt_mul_left hcube (Nat.zero_le _)
  have hr : r.Prime := by
    by_contra hr
    have hsmall := Nat.minFac_sq_le_self (n := r) (by omega) hr
    have hdiv : r.minFac ∣ n :=
      (Nat.minFac_dvd r).trans (by rw [he]; exact dvd_mul_left _ _)
    have hle : q ≤ r.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (show r ≠ 1 by omega)).two_le hdiv
    exact (not_le_of_gt hrq) ((Nat.pow_le_pow_left hle 2).trans hsmall)
  exact ⟨q, r, hq, hr, htwo, hqr, hrq, he⟩

private lemma shorten {n q r : ℕ} (hr : r.Prime) (he : n = q * r)
    (ht : 2 ^ n ≡ 2 [MOD n]) : 2 ^ q ≡ 2 [MOD r] := by
  let : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ n := by rw [he]; exact dvd_mul_left _ _
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (ht.of_dvd hd)
  rw [he, Nat.cast_pow, pow_mul, ZMod.pow_card, ← Nat.cast_pow] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h

/-- Unbounded prime indices in one progression passing a small-divisor
sieve and a modular exponentiation test. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧
    (∀ d : ℕ, d.Prime → d ^ 3 ≤ p.fib → ¬ d ∣ p.fib) ∧
    2 ^ p.fib ≡ 2 [MOD p.fib]

/-- A bound on prime indices of balanced products with a cross congruence
from the smaller factor to the larger one. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B ≤ p → p.Prime → ∀ q r : ℕ,
    q.Prime → r.Prime → q % 4 = 1 → r % 4 = 1 → q < r → r < q ^ 2 →
    2 ^ q ≡ 2 [MOD r] → p.fib ≠ q * r

theorem main : H1 → H2 → OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1.H2 := by
  intro supply bound N
  obtain ⟨B, hb⟩ := bound
  obtain ⟨p, hlarge, hp, hres, hs, ht⟩ := supply (max 7 (max B N))
  have ho : Odd p := ⟨p / 2, by omega⟩
  refine ⟨p, by omega, hp, ho, ?_⟩
  by_contra hc
  have hn : 8 ≤ p.fib := le_trans (by decide : 8 ≤ Nat.fib 7) (Nat.fib_mono (by omega))
  obtain ⟨q, r, hq, hr, htwo, hqr, hrq, he⟩ := split_rough hn hc hs (nonsquare hres)
  exact hb p (by omega) hp q r hq hr
    (factor_class ho hq (by omega) (by rw [he]; exact dvd_mul_right _ _))
    (factor_class ho hr (by omega) (by rw [he]; exact dvd_mul_left _ _))
    hqr hrq (shorten hr he ht) he

end OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1_H2_R1
