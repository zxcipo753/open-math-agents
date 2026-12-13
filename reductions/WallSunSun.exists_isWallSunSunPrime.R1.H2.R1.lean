import OMAReductions.R_WallSunSun_exists_isWallSunSunPrime_R1
import Mathlib

/-!
# From a reciprocal sum modulo a prime to a square divisor at a factorial index

For a prime congruent to one modulo five, take a root r of X² - X - 1 modulo p.
Its p-th power has order dividing p - 1 modulo p². The obstruction to this
power still solving the quadratic is measured in H1 by a sum over the second
fifth of the residue interval. H2 asks for unbounded vanishing of that sum.

The proof constructs the root from a fifth root of unity. When the obstruction
vanishes, the two lifted roots give the same (p - 1)-st power. Their difference
has square five, so the recurrence gives a square divisor at index p - 1.
-/

namespace OMA.R_WallSunSun_exists_isWallSunSunPrime_R1_H2_R1

private lemma split_root {p : ℕ} (hp : p.Prime) (hm : p % 5 = 1) :
    ∃ r : ℕ, r ^ 2 ≡ r + 1 [MOD p] ∧ r.Coprime p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : 5 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 5 hd
  let x : ZMod p := u
  have hx : x ^ 5 = 1 := by
    have he : u ^ 5 = 1 := hu ▸ pow_orderOf_eq_one u
    simpa [x] using congrArg (fun a : (ZMod p)ˣ => (a : ZMod p)) he
  have hn : x ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    simp [this] at hu
  have hs : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0 := by
    apply (mul_eq_zero.mp (show (x - 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 0 by
      linear_combination hx)).resolve_left (sub_ne_zero.mpr hn)
  let y := -(x + x ^ 4)
  have hy : y ^ 2 = y + 1 := by
    dsimp [y]
    linear_combination (x ^ 3 + 2) * hx + hs
  have hne : y ≠ 0 := by
    intro h
    simp [h] at hy
  refine ⟨y.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_,
    (ZMod.isUnit_iff_coprime _ _).mp ?_⟩
  · simpa using hy
  · simpa using isUnit_iff_ne_zero.mpr hne

private lemma fib_identity {R : Type*} [CommRing R] (x y : R)
    (hx : x ^ 2 = x + 1) (hy : y ^ 2 = y + 1) (n : ℕ) :
    (Nat.fib n : R) * (x - y) = x ^ n - y ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h₀ h₁ =>
    rw [Nat.fib_add_two, Nat.cast_add, add_mul, h₀, h₁, pow_add x k 2,
      pow_add y k 2, hx, hy, pow_succ x k, pow_succ y k]
    ring

private lemma square_factor {p r : ℕ} (hp : p.Prime) (hb : 5 < p) (hc : r.Coprime p)
    (h : (r ^ p) ^ 2 ≡ r ^ p + 1 [MOD p ^ 2]) :
    p ^ 2 ∣ Nat.fib (p - 1) := by
  let x : ZMod (p ^ 2) := (r : ZMod (p ^ 2)) ^ p
  let y := 1 - x
  have hx : x ^ 2 = x + 1 := by
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hy : y ^ 2 = y + 1 := by
    dsimp [y]
    linear_combination hx
  have hpow : x ^ (p - 1) = 1 := by
    have ht := Nat.ModEq.pow_totient (hc.pow_right 2)
    rw [Nat.totient_prime_pow_succ hp 1, pow_one, pow_mul] at ht
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have hev : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  have hxy : x * y = -1 := by
    dsimp [y]
    linear_combination -hx
  have hypow : y ^ (p - 1) = 1 := by
    have hh := congrArg (fun a => a ^ (p - 1)) hxy
    simpa only [mul_pow, hpow, one_mul, hev.neg_one_pow] using hh
  have hf := fib_identity x y hx hy (p - 1)
  rw [hpow, hypow, sub_self] at hf
  have hs : (x - y) ^ 2 = 5 := by
    dsimp [y]
    linear_combination 4 * hx
  have h5 : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr fun hdiv =>
    (not_le.mpr hb) (Nat.le_of_dvd (by decide) hdiv)
  have hu : IsUnit (5 : ZMod (p ^ 2)) := by
    simpa using (ZMod.isUnit_iff_coprime 5 (p ^ 2)).mpr (h5.symm.pow_right 2)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply hu.mul_left_cancel
  rw [mul_zero, mul_comm, ← hs, sq (x - y), ← mul_assoc, hf, zero_mul]

/-- Identify the defect of the p-th power lift by a finite reciprocal sum. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → 5 < p → p % 5 = 1 → r ^ 2 ≡ r + 1 [MOD p] →
    let s := ∑ j ∈ Finset.Ioc (p / 5) (2 * p / 5), (j : ZMod p)⁻¹
    (r ^ p) ^ 2 ≡ r ^ p + 1 + p * r * s.val [MOD p ^ 2]

/-- Unbounded primes in the split progression with zero reciprocal sum. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p > B, p.Prime ∧ p % 5 = 1 ∧
    (∑ j ∈ Finset.Ioc (p / 5) (2 * p / 5), (j : ZMod p)⁻¹) = 0

theorem main : H1 → H2 → OMA.R_WallSunSun_exists_isWallSunSunPrime_R1.H2 := by
  intro defect vanish B
  obtain ⟨p, hb, hp, hm, hz⟩ := vanish (max B 5)
  obtain ⟨r, hr, hc⟩ := split_root hp hm
  have h := defect p r hp (by omega) hm hr
  simp only [hz, ZMod.val_zero, mul_zero, add_zero] at h
  refine ⟨p - 1, by omega, p, by omega, hp, ?_⟩
  exact (square_factor hp (by omega) hc h).trans
    (Nat.fib_dvd _ _ (Nat.dvd_factorial (by omega) le_rfl))

end OMA.R_WallSunSun_exists_isWallSunSunPrime_R1_H2_R1
