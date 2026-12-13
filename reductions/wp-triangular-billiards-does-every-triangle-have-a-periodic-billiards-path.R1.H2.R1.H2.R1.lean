import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R1
import Mathlib

/-!
# Semicircle Height Bound, Strict Non-Collinearity, and 112-Degree Splitting for Obtuse Triangular Billiards

Refines `wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R1.H2`
(strictly obtuse scalene triangles with apex angle `> 100° = 5π/9`) by proving unconditionally:
1. From `0 < x < 1/2`, `0 < y`, and `x^2 + y^2 < x`, the altitude satisfies `y < 1/2`
   (since `y^2 < x * (1 - x) = 1/4 - (x - 1/2)^2 < 1/4`).
2. The exact Lagrange identity `(x^2 + y^2) * ((1 - x)^2 + y^2) - (x^2 + y^2 - x)^2 = y^2 > 0`,
   showing the apex angle `θ = ∠((0, 0), (x, y), (1, 0))` is strictly less than `π` (strict
   non-collinearity of the triangle).
3. Splits the remaining obtuse regime `5π/9 < θ < π` at the 112-degree threshold `28π/45` into
   `H1` (`5π/9 < θ ≤ 28π/45`) and `H2` (`28π/45 < θ < π`).
-/

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R1_H2_R1

private lemma altitude_lt_half {x y : ℝ} (hx2 : x < 1 / 2) (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 < x) :
    y < 1 / 2 := by
  have hsq : y ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma inner_coords (u w : Plane) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_coords (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
  ring

private lemma apex_angle_lt_pi {x y : ℝ} (hy : 0 < y) :
    EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) < Real.pi := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle]
  have hne_u : ((!₂[0, 0] : Plane) -ᵥ (!₂[x, y] : Plane)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun w : Plane => w 1) h
    simp at h1
    linarith
  have hne_v : ((!₂[1, 0] : Plane) -ᵥ (!₂[x, y] : Plane)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun w : Plane => w 1) h
    simp at h1
    linarith
  set u : Plane := (!₂[0, 0] : Plane) -ᵥ (!₂[x, y] : Plane)
  set v : Plane := (!₂[1, 0] : Plane) -ᵥ (!₂[x, y] : Plane)
  have hu0 : u 0 = -x := by simp [u]
  have hu1 : u 1 = -y := by simp [u]
  have hv0 : v 0 = 1 - x := by simp [v]
  have hv1 : v 1 = -y := by simp [v]
  have hdot : inner ℝ u v = x ^ 2 + y ^ 2 - x := by
    rw [inner_coords, hu0, hu1, hv0, hv1]
    ring
  have hnu : ‖u‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [norm_sq_coords, hu0, hu1]; ring
  have hnv : ‖v‖ ^ 2 = (1 - x) ^ 2 + y ^ 2 := by
    rw [norm_sq_coords, hv0, hv1]; ring
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne_u
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne_v
  have hlagrange : ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 = y ^ 2 := by
    rw [hnu, hnv, hdot]
    ring
  have hstrict : -1 < inner ℝ u v / (‖u‖ * ‖v‖) := by
    rw [lt_div_iff₀ (mul_pos hnu_pos hnv_pos)]
    nlinarith [mul_pos hnu_pos hnv_pos, sq_pos_of_pos hy]
  rw [← Real.arccos_neg_one]
  exact Real.arccos_lt_arccos (by linarith) hstrict (by
    rw [div_le_one (mul_pos hnu_pos hnv_pos)]
    exact (real_inner_le_norm u v))

/-- Strictly obtuse scalene triangles with `y < 1/2` and apex angle in `(100°, 112°]`. -/
def H1 : Prop :=
  ∀ x y : ℝ, 0 < x → x < 1 / 2 → 0 < y → y < 1 / 2 → x ^ 2 + y ^ 2 < x →
    5 * Real.pi / 9 < EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) →
    EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) ≤ 28 * Real.pi / 45 →
    HasPeriodicBilliardPath (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane)

/-- Strictly obtuse scalene triangles with `y < 1/2` and apex angle in `(112°, 180°)`. -/
def H2 : Prop :=
  ∀ x y : ℝ, 0 < x → x < 1 / 2 → 0 < y → y < 1 / 2 → x ^ 2 + y ^ 2 < x →
    28 * Real.pi / 45 < EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) →
    EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) < Real.pi →
    HasPeriodicBilliardPath (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane)

theorem main : H1 → H2 →
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R1.H2 := by
  intro h1 h2 x y hx hx2 hy hxy h100
  have hy2 : y < 1 / 2 := altitude_lt_half hx2 hy hxy
  have hltpi : EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) < Real.pi :=
    apex_angle_lt_pi hy
  rcases le_or_gt (EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane))
      (28 * Real.pi / 45) with hle | hgt
  · exact h1 x y hx hx2 hy hy2 hxy h100 hle
  · exact h2 x y hx hx2 hy hy2 hxy hgt hltpi

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R1_H2_R1
