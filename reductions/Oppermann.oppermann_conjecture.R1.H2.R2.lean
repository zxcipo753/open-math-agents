import OMAReductions.R_Oppermann_oppermann_conjecture_R1
import Mathlib

/-!
# Prime weights on opposite sides of a square

The two open estimates concern total mass and its imbalance across the square.
In the punctured window, a proper prime power has exponent at least three.
Moreover, two powers of the same prime cannot both lie there, since the ratio
of the endpoints is less than two. Thus even across both sides together we
can charge each composite contribution to a distinct prime at most x/10.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_R1_H2_R2

open Finset ArithmeticFunction

/-- Lower bound for the total weight, omitting the central square. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 < x →
    (x : ℝ) ≤ (∑ n ∈ Ioo (x * (x - 1)) (x ^ 2), vonMangoldt n) +
      ∑ n ∈ Ioo (x ^ 2) (x * (x + 1)), vonMangoldt n

/-- Cancellation in the signed difference of the two adjacent sums. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 < x →
    |(∑ n ∈ Ioo (x * (x - 1)) (x ^ 2), vonMangoldt n) -
      ∑ n ∈ Ioo (x ^ 2) (x * (x + 1)), vonMangoldt n| ≤ (x : ℝ) / 2

private lemma no_square {x p : ℕ} (hl : x * (x - 1) < p ^ 2)
    (hu : p ^ 2 < x * (x + 1)) : p ^ 2 = x ^ 2 := by
  rcases lt_trichotomy p x with h | rfl | h
  · rw [pow_two] at hl
    exact (hl.not_ge (Nat.mul_le_mul h.le (by omega))).elim
  · rfl
  · rw [pow_two] at hu
    exact (hu.not_ge (Nat.mul_le_mul h.le h)).elim

private lemma base_bound {x p : ℕ} (hx : 1000 < x) (hp : p ^ 3 < x * (x + 1)) :
    10 * p ≤ x := by
  have h : 1000 * (x + 1) ≤ x ^ 2 := by
    nlinarith [Nat.mul_le_mul_right x hx]
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  nlinarith only [Nat.mul_le_mul_left 1000 hp.le, Nat.mul_le_mul_left x h]

private lemma exponent_unique {x p i j : ℕ} (hx : 1000 < x) (hp : p.Prime)
    (hl : x * (x - 1) < p ^ i) (hu : p ^ j < x * (x + 1)) : j ≤ i := by
  by_contra! hij
  have h : x * (x + 1) ≤ x * (x - 1) * 2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left x (by omega)
  apply hu.not_ge
  calc
    _ ≤ x * (x - 1) * 2 := h
    _ ≤ p ^ i * p := Nat.mul_le_mul hl.le hp.two_le
    _ = p ^ (i + 1) := (pow_succ _ _).symm
    _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hij

/-- In any part of the punctured window the composite mass is bounded by
the sum of logarithms of the primes up to a cube-root cutoff. -/
theorem composite_mass {x y : ℕ} (hx : 1000 < x)
    (hy : ∀ p : ℕ, p ^ 3 < x * (x + 1) → p ≤ y)
    (s : Finset ℕ) (hs : ∀ n ∈ s, x * (x - 1) < n ∧ n < x * (x + 1) ∧ n ≠ x ^ 2)
    (hc : ∀ n ∈ s, ¬ n.Prime) :
    (∑ n ∈ s, vonMangoldt n) ≤ Chebyshev.theta y := by
  classical
  let t := s.filter IsPrimePow
  have rep {n : ℕ} (hn : n ∈ t) :
      ∃ k : ℕ, n.minFac.Prime ∧ 3 ≤ k ∧ n.minFac ^ k = n := by
    obtain ⟨hns, hpow⟩ := mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    obtain ⟨hl, hu, hne⟩ := hs _ hns
    have h1 : k ≠ 1 := by
      rintro rfl
      exact hc _ hns (by simpa using hp)
    have h2 : k ≠ 2 := by
      rintro rfl
      exact hne (no_square hl hu)
    rw [hp.pow_minFac hk.ne']
    exact ⟨k, hp, by omega, rfl⟩
  have inj : Set.InjOn Nat.minFac (t : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨i, hp, _, hi⟩ := rep ha
    obtain ⟨j, _, _, hj⟩ := rep hb
    obtain ⟨al, au, _⟩ := hs a (mem_filter.mp ha).1
    obtain ⟨bl, bu, _⟩ := hs b (mem_filter.mp hb).1
    rw [← hab] at hj
    have ij : i = j := le_antisymm
      (exponent_unique hx hp (by rw [hj]; exact bl) (by rw [hi]; exact au))
      (exponent_unique hx hp (by rw [hi]; exact al) (by rw [hj]; exact bu))
    exact hi.symm.trans (ij ▸ hj : a.minFac ^ i = b)
  have sub : t.image Nat.minFac ⊆ y.primesLE := by
    intro p h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    obtain ⟨k, hp, hk, he⟩ := rep hn
    refine Nat.mem_primesLE.mpr ⟨hy _ ?_, hp⟩
    apply lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos hk)
    rw [he]
    exact (hs _ (mem_filter.mp hn).1).2.1
  calc
    _ = ∑ n ∈ t, vonMangoldt n :=
      (sum_filter_of_ne fun _ _ h => vonMangoldt_ne_zero_iff.mp h).symm
    _ = ∑ p ∈ t.image Nat.minFac, Real.log p := by
      rw [sum_image inj]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨k, hp, hk, he⟩ := rep hn
      calc
        _ = vonMangoldt (n.minFac ^ k) := congrArg _ he.symm
        _ = Real.log n.minFac := by
          rw [vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp]
    _ ≤ Chebyshev.theta y := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)

private lemma prime_of_mass {x : ℕ} (hx : 1000 < x) (s : Finset ℕ)
    (hs : ∀ n ∈ s, x * (x - 1) < n ∧ n < x * (x + 1) ∧ n ≠ x ^ 2)
    (hm : (x : ℝ) / 4 ≤ ∑ n ∈ s, vonMangoldt n) : ∃ p ∈ s, p.Prime := by
  by_contra! hc
  have hy (p : ℕ) (hp : p ^ 3 < x * (x + 1)) : p ≤ x / 10 := by
    have := base_bound hx hp
    omega
  have h := (hm.trans (composite_mass hx hy s hs hc)).trans
    (Chebyshev.theta_le_log4_mul_x (by positivity))
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hfloor : 10 * ((x / 10 : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (show 10 * (x / 10) ≤ x by omega)
  have xpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  linarith [h.trans (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (x / 10)))]

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_R1.H2 := by
  intro total balance x hx
  have ht := total x hx
  obtain ⟨hl, hr⟩ := abs_le.mp (balance x hx)
  have lo : x * (x - 1) ≤ x ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left x (by omega)
  have hi : x ^ 2 ≤ x * (x + 1) := by
    rw [pow_two]
    exact Nat.mul_le_mul_left x (by omega)
  constructor
  · apply prime_of_mass hx
    · intro n hn
      obtain ⟨a, b⟩ := mem_Ioo.mp hn
      exact ⟨a, b.trans_le hi, b.ne⟩
    · linarith
  · apply prime_of_mass hx
    · intro n hn
      obtain ⟨a, b⟩ := mem_Ioo.mp hn
      exact ⟨lo.trans_lt a, b, a.ne'⟩
    · linarith

end OMA.R_Oppermann_oppermann_conjecture_R1_H2_R2
