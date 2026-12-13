import FormalConjectures.Wikipedia.PrimesAndPerfectSquares

/-! A cubic sieve cutoff leaves only primes and balanced semiprimes.
Compare their dyadic counts at the common scale X divided by log base two of X. -/

namespace OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2

open scoped Classical

/-- A lower sieve bound along an unbounded sequence of intervals. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧ X < ((Finset.Ioc X (2 * X)).filter fun n =>
      n ^ 2 + 1 < (n ^ 2 + 1).minFac ^ 3).card * Nat.log 2 X

/-- An eventual upper bound for the balanced two-prime contribution. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B < X → ((Finset.Ioc X (2 * X)).filter fun n =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n ^ 2 + 1 = p * q ∧ q < p ^ 2).card * Nat.log 2 X ≤ X

lemma classify (m : ℕ) (hm : 1 < m) (rough : m < m.minFac ^ 3) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q ∧ q < p ^ 2 := by
  let p := m.minFac
  obtain ⟨q, eq⟩ : p ∣ m := Nat.minFac_dvd m
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have hq : 0 < q := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at eq
    omega
  have low : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← eq, ← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hc
  have high : q < p ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [← eq, ← pow_succ']
    exact rough
  refine ⟨p, q, hp, ?_, low, eq, high⟩
  by_contra h
  have hq1 : q ≠ 1 := ne_of_gt (lt_of_lt_of_le hp.one_lt low)
  have hd : q.minFac ∣ m := dvd_trans (Nat.minFac_dvd q) (by rw [eq]; exact dvd_mul_left q p)
  have le : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le hd
  exact high.not_ge ((Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self hq h))

theorem main : H1 → H2 → type_of% @PrimesAndPerfectSquares.infinite_prime_sq_add_one := by
  intro lower upper
  obtain ⟨B, bound⟩ := upper
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨X, hx, mass⟩ := lower (max N B)
  have missing : ¬ ((Finset.Ioc X (2 * X)).filter fun n =>
      n ^ 2 + 1 < (n ^ 2 + 1).minFac ^ 3) ⊆ ((Finset.Ioc X (2 * X)).filter fun n =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n ^ 2 + 1 = p * q ∧ q < p ^ 2) := by
    intro sub
    exact mass.not_ge ((Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans
      (bound X (by omega)))
  obtain ⟨n, hn, out⟩ := Finset.not_subset.mp missing
  obtain ⟨interval, rough⟩ := Finset.mem_filter.mp hn
  have hnX := (Finset.mem_Ioc.mp interval).1
  refine ⟨n, Nat.prime_iff.mp ?_, by omega⟩
  by_contra hc
  have hn0 : 0 < n := by omega
  apply out
  have hsq : 0 < n ^ 2 := by positivity
  exact Finset.mem_filter.mpr ⟨interval, classify (n ^ 2 + 1) (by omega) rough hc⟩

end OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2
