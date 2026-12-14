import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R1
import Mathlib

/-! Use the factorisation of the two remaining unit fractions to obtain
a divisor test on the reduced denominator of the deficit. -/

namespace OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

/-- A harmonic sum with three full blocks already exceeds the
allowed surplus for all sufficiently large starting points. -/
def H1 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 3 * N < m →
    (A : ℚ) < (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1)

/-- For a near-consecutive family with few outliers, exclude small
divisors of the square of the deficit denominator in the residue
class of its negative modulo the numerator, above the last row. -/
def H2 : Prop :=
  ∀ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    N ≤ m + 1 → m ≤ 3 * N → StrictMono a → (∀ i, N ≤ a i) →
    (univ.filter fun i => N+m-1 < a i).card ^ 2 ≤ B * N →
    let r : ℚ := 1 - ∑ i, 1 / (a i : ℚ)
    let u := r.num
    let v := (r.den : ℤ)
    0 < u → ∀ d : ℤ, 0 < d → d < v → d ∣ v ^ 2 → u ∣ v + d →
      (∀ i, u * a i < v + d) → False

theorem main : H1 → H2 → OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1.H2 := by
  intro growth exclude A
  filter_upwards [growth A, exclude (28*A), eventually_ge_atTop 1] with N hN test pos
  intro m a low mono lower scaled bound q z hq before hqz eq
  have hm : m ≤ 3 * N := le_of_not_gt fun h => (hN m h).not_ge scaled
  let t := (univ.filter fun i => N+m-1 < a i).card
  have ht : t ≤ m := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_filter_le univ (fun i => N+m-1 < a i))
  have few : t ^ 2 ≤ 28 * A * N := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      N * t ^ 2 ≤ A * ((N+m-1) * ((N+m-1) + t)) := bound
      _ ≤ A * ((4*N) * (7*N)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = N * (28 * A * N) := by ring
  let r : ℚ := 1 - ∑ i, 1 / (a i : ℚ)
  let u := r.num
  let v := (r.den : ℤ)
  have vp : 0 < v := by unfold v; exact_mod_cast r.den_pos
  have qp : 0 < (q : ℤ) := by omega
  have zp : 0 < (z : ℤ) := by omega
  have cross : u * q * z = v * ((z : ℤ) + q) := by
    have rat : (u : ℚ) / (v : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) := by
      simpa only [u, v, Int.cast_natCast, Rat.num_div_den] using
        (show (r.num : ℚ) / r.den = 1 / (q : ℚ) + 1 / (z : ℚ) from
          (Rat.num_div_den r).trans eq)
    have v0 : (v : ℚ) ≠ 0 := by exact_mod_cast vp.ne'
    have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast qp.ne'
    have z0 : (z : ℚ) ≠ 0 := by exact_mod_cast zp.ne'
    have e : (u : ℚ) * q * z = (v : ℚ) * ((z : ℚ) + q) := by
      field_simp at rat
      linarith
    exact_mod_cast e
  let d := u * q - v
  have dz : d * z = v * q := by unfold d; linarith
  have dp : 0 < d := pos_of_mul_pos_left (dz.symm ▸ mul_pos vp qp) zp.le
  have dv : d < v := by
    apply lt_of_mul_lt_mul_right _ zp.le
    rw [dz]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hqz) vp
  have ud : v + d = u * q := by unfold d; ring
  have up : 0 < u := pos_of_mul_pos_left (ud ▸ add_pos vp dp) qp.le
  refine test m a low hm mono lower few up d dp dv ?_ ⟨q, ud⟩ ?_
  · refine ⟨u * z - v, ?_⟩
    unfold d
    linear_combination -u * cross
  · intro i
    rw [ud]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast before i) up

end OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1_H2_R1
