import OMAReductions.R_OeisA232194_conjecture_5_R1_H2_R1
import Mathlib

/-!
# Recovering the parameter from a near power

For x in the upper half of the interval, the excess over x^4 lies in
(0, 2x²]. Consecutive p-th powers at or above x^4 are farther apart
than this for p ≥ 3. Only the first power strictly above x^4 can work,
and equality at the lower endpoint rules out the whole interval.

For excess r, completing the square gives (2n - x)² = x² + 4r.
This recovers the unique possible n from x and a prime exponent alone.
The remaining questions concern repeated positive values of this map,
first for cubes and then for collisions involving a larger exponent.
-/

namespace OMA.R_OeisA232194_conjecture_5_R1_H2_R1_H2_R1

/-- The only possible base for exponent p. -/
private def nextBase (x p : ℕ) : ℕ := Nat.nthRoot p (x ^ 4) + 1

/-- Return the recovered parameter, with zero for a failed test. -/
private def parameter (x p : ℕ) : ℕ :=
  let t := Nat.nthRoot p (x ^ 4)
  let r := nextBase x p ^ p - x ^ 4
  let d := x ^ 2 + 4 * r
  let s := d.sqrt
  if t ^ p < x ^ 4 ∧ 0 < r ∧ r ≤ 2 * x ^ 2 ∧ s ^ 2 = d ∧ (x + s) % 2 = 0 then
    (x + s) / 2
  else 0

/-- Prime exponents in the finite search range at x. -/
private def eligible (x p : ℕ) : Prop :=
  p.Prime ∧ 3 ≤ p ∧ p ≤ Nat.log 2 (x ^ 4 + 2 * x ^ 2)

private lemma power_gap {x u p : ℕ} (hx : 0 < x) (hp : 3 ≤ p) (hu : x ^ 4 ≤ u ^ p) :
    u ^ p + 2 * x ^ 2 < (u + 1) ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hu0 : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega, zero_pow (by omega : 3 + k ≠ 0)] at hu
    exact (Nat.pow_pos hx).not_ge hu
  have hsq : x ^ 2 ≤ u ^ (2 + k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, ← pow_mul]
    exact hu.trans (Nat.pow_le_pow_right hu0 (by omega))
  calc
    _ < u ^ (3 + k) + 3 * u ^ (2 + k) := by
      have : 0 < x ^ 2 := Nat.pow_pos hx
      omega
    _ = (u ^ 3 + 3 * u ^ 2) * u ^ k := by rw [pow_add, pow_add u 2]; ring
    _ ≤ (u + 1) ^ 3 * (u + 1) ^ k := by
      apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.le_succ u) _)
      nlinarith
    _ = _ := (pow_add _ _ _).symm

private lemma forced_base {x p a : ℕ} (hx : 0 < x) (hp : 3 ≤ p)
    (lo : x ^ 4 < a ^ p) (hi : a ^ p ≤ x ^ 4 + 2 * x ^ 2) :
    a = nextBase x p ∧ Nat.nthRoot p (x ^ 4) ^ p < x ^ 4 := by
  let t := Nat.nthRoot p (x ^ 4)
  have hp0 : p ≠ 0 := by omega
  have ht : t ^ p ≤ x ^ 4 := Nat.pow_nthRoot_le (Or.inl hp0)
  have hta := (Nat.pow_lt_pow_iff_left hp0).mp (ht.trans_lt lo)
  have hn : x ^ 4 < (t + 1) ^ p := by
    by_contra! he
    have : t + 1 ≤ t := (Nat.le_nthRoot_iff hp0).mpr he
    omega
  change a = t + 1 ∧ t ^ p < x ^ 4
  constructor
  · by_contra hne
    have h := (power_gap hx hp hn.le).trans_le
      (Nat.pow_le_pow_left (by omega : t + 1 + 1 ≤ a) p)
    omega
  · by_contra! he
    have h := (power_gap hx hp he).trans_le
      (Nat.pow_le_pow_left (by omega : t + 1 ≤ a) p)
    omega

private lemma recover {n x p a : ℕ} (hx : x < n) (hn : n ≤ 2 * x) (hp : 3 ≤ p)
    (he : a ^ p = x ^ 4 + n * (n - x)) :
    p ≤ Nat.log 2 (x ^ 4 + 2 * x ^ 2) ∧ parameter x p = n := by
  have hx0 : 0 < x := by omega
  have hpos : 0 < n * (n - x) := Nat.mul_pos (by omega) (by omega)
  have hb : n * (n - x) ≤ 2 * x ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hn (by omega)
  have lo : x ^ 4 < a ^ p := by omega
  have hi : a ^ p ≤ x ^ 4 + 2 * x ^ 2 := by omega
  have ha : 2 ≤ a := by
    have h1 : 1 ^ p ≤ x ^ 4 := by rw [one_pow]; exact Nat.pow_pos hx0
    exact (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp (h1.trans_lt lo)
  refine ⟨Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left ha p).trans hi), ?_⟩
  obtain ⟨heq, hstrict⟩ := forced_base hx0 hp lo hi
  have hd : x ^ 2 + 4 * (n * (n - x)) = (2 * n - x) ^ 2 := by
    rw [show 2 * n - x = n + (n - x) by omega]
    nlinarith [congrArg (fun t : ℕ => t ^ 2) (show n - x + x = n by omega)]
  unfold parameter
  dsimp only
  rw [← heq, he, Nat.add_sub_cancel_left, hd, Nat.sqrt_eq']
  rw [if_pos ⟨hstrict, hpos, hb, rfl, by omega⟩]
  omega

/-- Exactness of the test in both directions for positive parameters. -/
private lemma parameter_spec {n x p : ℕ} (hn : 0 < n) (hp : 3 ≤ p) :
    (p ≤ Nat.log 2 (x ^ 4 + 2 * x ^ 2) ∧ parameter x p = n) ↔
    (x < n ∧ n ≤ 2 * x ∧ ∃ a : ℕ, a ^ p = x ^ 4 + n * (n - x)) := by
  constructor
  · rintro ⟨_, h⟩
    let r := nextBase x p ^ p - x ^ 4
    let s := Nat.sqrt (x ^ 2 + 4 * r)
    unfold parameter at h
    dsimp only at h
    split at h
    · rename_i test
      obtain ⟨_, hr, hb, hs, hpar⟩ := test
      change 0 < r at hr
      change r ≤ 2 * x ^ 2 at hb
      change s ^ 2 = x ^ 2 + 4 * r at hs
      change (x + s) % 2 = 0 at hpar
      change (x + s) / 2 = n at h
      have hx : x < s := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
      have hs' : s ≤ 3 * x :=
        (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
      have hlin : x + s = 2 * n := by omega
      have hd : s = n + (n - x) := by omega
      have he : r = n * (n - x) := by
        rw [hd] at hs
        nlinarith [congrArg (fun t : ℕ => t ^ 2) (show n - x + x = n by omega)]
      refine ⟨by omega, by omega, nextBase x p, ?_⟩
      unfold r at hr he
      omega
    · omega
  · rintro ⟨hx, hb, a, he⟩
    exact recover hx hb hp he

private lemma extract {x n : ℕ} (hn : 1000 < n)
    (hx : x ∈ Finset.Ico ((n + 1) / 2) n)
    (hit : ∃ a k : ℕ, 3 ≤ k ∧ Odd k ∧ a ^ k = x ^ 4 + n * (n - x)) :
    ∃ p : ℕ, eligible x p ∧ parameter x p = n := by
  obtain ⟨a, k, hk, ho, he⟩ := hit
  have hp := Nat.minFac_prime (by omega : k ≠ 1)
  have odd := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.minFac_dvd k))
  have h3 : 3 ≤ k.minFac := by have := hp.two_le; omega
  have hpow : ∃ b : ℕ, b ^ k.minFac = x ^ 4 + n * (n - x) := by
    obtain ⟨j, hj⟩ := Nat.minFac_dvd k
    refine ⟨a ^ j, ?_⟩
    rw [← pow_mul, mul_comm j, ← hj, he]
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx
  obtain ⟨bound, value⟩ := (parameter_spec (by omega : 0 < n) h3).mpr
    ⟨hu, by omega, hpow⟩
  exact ⟨_, ⟨hp, h3, bound⟩, value⟩

private lemma large_or_cube {x p : ℕ} (hp : eligible x p) : 5 ≤ p ∨ p = 3 := by
  have h := hp.1.eq_two_or_odd
  have h3 := hp.2.1
  omega

/-- No three distinct indices have the same cubic parameter above 1000. -/
def H1 : Prop :=
  ∀ x y z : ℕ, 1000 < parameter x 3 →
    parameter y 3 = parameter x 3 → parameter z 3 = parameter x 3 →
    x ≠ y → x ≠ z → y = z

/-- A value above 1000 obtained with a prime exponent at least five
has at most one other index, allowing arbitrary eligible exponents there. -/
def H2 : Prop :=
  ∀ x p : ℕ, eligible x p → 5 ≤ p → 1000 < parameter x p →
    ∀ y q z r : ℕ, eligible y q → eligible z r →
    parameter y q = parameter x p → parameter z r = parameter x p →
    x ≠ y → x ≠ z → y = z

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_5_R1_H2_R1.H2 := by
  classical
  intro cubes large n hn
  change ((Finset.Ico ((n + 1) / 2) n).filter fun x =>
    ∃ a k : ℕ, 3 ≤ k ∧ Odd k ∧ a ^ k = x ^ 4 + n * (n - x)).card ≤ 2
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨p, hp, ex⟩ := extract hn (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  obtain ⟨q, hq, ey⟩ := extract hn (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  obtain ⟨r, hr, ez⟩ := extract hn (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  rcases large_or_cube hp with h | rfl
  · exact hyz (large x p hp h (ex.symm ▸ hn) y q z r hq hr
      (ey.trans ex.symm) (ez.trans ex.symm) hxy hxz)
  rcases large_or_cube hq with h | rfl
  · exact hxz (large y q hq h (ey.symm ▸ hn) x 3 z r hp hr
      (ex.trans ey.symm) (ez.trans ey.symm) hxy.symm hyz)
  rcases large_or_cube hr with h | rfl
  · exact hxy (large z r hr h (ez.symm ▸ hn) x 3 y 3 hp hq
      (ex.trans ez.symm) (ey.trans ez.symm) hxz.symm hyz.symm)
  exact hyz (cubes x y z (ex.symm ▸ hn) (ey.trans ex.symm) (ez.trans ex.symm) hxy hxz)

end OMA.R_OeisA232194_conjecture_5_R1_H2_R1_H2_R1
