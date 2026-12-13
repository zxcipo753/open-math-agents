import OMAStatements.S_opg_dense_rational_distance_sets_in_the_plane
import Mathlib

/-!
# Dense Rational Distance Sets in the Plane: Quadratic-Form Lifting and Rational-Box Density

Reduces Ulam's problem (`opg-dense-rational-distance-sets-in-the-plane`) by proving unconditionally
the quadratic-field scaling and metric lifting theorem:
Given any positive integer `D > 0` and any set `T ⊆ ℚ × ℚ` such that:
1. For every pair `p, q ∈ T`, `(p.1 - q.1)^2 + D * (p.2 - q.2)^2` is the square of a rational
   number, and
2. `T` meets every nonempty rational open rectangle `(a, b) × (c, d)` (`a < b`, `c < d` in `ℚ`),

the scaled plane image `S = { (p.1, p.2 * √D) | p ∈ T } ⊆ EuclideanSpace ℝ (Fin 2)` satisfies:
- every pair of points in `S` has rational Euclidean distance `|r|`, and
- `S` meets every nonempty rational open rectangle `(a, b) × (c, d)` in `ℝ²` (using density of `ℚ`
  in `ℝ` to pull `(c, d)` back along multiplication by `√D > 0`).

This cleanly separates Ulam's problem into:
- `H1`: the pure arithmetic/rational-points core over `ℚ × ℚ` (no `ℝ`, no `dist`, no `Dense`),
- `H2`: the topological density bridge showing any subset of `EuclideanSpace ℝ (Fin 2)` meeting
  every rational open rectangle is dense.
-/

namespace OMA.R_opg_dense_rational_distance_sets_in_the_plane_R2

private noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by simp [mkPt]
private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := by simp [mkPt]

private lemma dist_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [mkPt_zero, mkPt_one, Real.dist_eq, sq_abs]

private lemma quadratic_lift_dist (D : ℕ) (p q : ℚ × ℚ) (r : ℚ)
    (hr : (p.1 - q.1) ^ 2 + (D : ℚ) * (p.2 - q.2) ^ 2 = r ^ 2) :
    ∃ s : ℚ, dist (mkPt (p.1 : ℝ) ((p.2 : ℝ) * Real.sqrt (D : ℝ)))
      (mkPt (q.1 : ℝ) ((q.2 : ℝ) * Real.sqrt (D : ℝ))) = (s : ℝ) := by
  refine ⟨|r|, ?_⟩
  rw [dist_mkPt]
  have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hR : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + (D : ℝ) * ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 = (r : ℝ) ^ 2 := by
    exact_mod_cast hr
  have hsum : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 +
      ((p.2 : ℝ) * Real.sqrt (D : ℝ) - (q.2 : ℝ) * Real.sqrt (D : ℝ)) ^ 2 = (r : ℝ) ^ 2 := by
    calc ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 +
          ((p.2 : ℝ) * Real.sqrt (D : ℝ) - (q.2 : ℝ) * Real.sqrt (D : ℝ)) ^ 2
        = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 +
          Real.sqrt (D : ℝ) ^ 2 * ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by ring
      _ = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + (D : ℝ) * ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by rw [hsqD]
      _ = (r : ℝ) ^ 2 := hR
  rw [hsum, Real.sqrt_sq_eq_abs]
  simp

private lemma quadratic_lift_boxes (D : ℕ) (hD : 0 < D) (T : Set (ℚ × ℚ))
    (hT : ∀ a b c d : ℚ, a < b → c < d →
      ∃ p ∈ T, a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun p : ℚ × ℚ => mkPt (p.1 : ℝ) ((p.2 : ℝ) * Real.sqrt (D : ℝ))) '' T
    ∀ a b c d : ℚ, a < b → c < d →
      ∃ x ∈ S, (a : ℝ) < x 0 ∧ x 0 < (b : ℝ) ∧ (c : ℝ) < x 1 ∧ x 1 < (d : ℝ) := by
  intro S a b c d hab hcd
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hcd_div : (c : ℝ) / Real.sqrt (D : ℝ) < (d : ℝ) / Real.sqrt (D : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hcd) hsqrt_pos
  obtain ⟨c', hc'1, hc'2⟩ := exists_rat_btwn hcd_div
  obtain ⟨d', hd'1, hd'2⟩ := exists_rat_btwn hc'2
  have hc'd' : c' < d' := by exact_mod_cast hd'1
  obtain ⟨p, hpT, hpa, hpb, hpc', hpd'⟩ := hT a b c' d' hab hc'd'
  refine ⟨mkPt (p.1 : ℝ) ((p.2 : ℝ) * Real.sqrt (D : ℝ)), ⟨p, hpT, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [mkPt_zero]; exact Rat.cast_lt.mpr hpa
  · rw [mkPt_zero]; exact Rat.cast_lt.mpr hpb
  · rw [mkPt_one]
    have h1 : (c : ℝ) / Real.sqrt (D : ℝ) < (p.2 : ℝ) :=
      lt_trans hc'1 (by exact_mod_cast hpc')
    exact (div_lt_iff₀ hsqrt_pos).mp h1
  · rw [mkPt_one]
    have h2 : (p.2 : ℝ) < (d : ℝ) / Real.sqrt (D : ℝ) :=
      lt_trans (by exact_mod_cast hpd') hd'2
    exact (lt_div_iff₀ hsqrt_pos).mp h2

/-- Pure arithmetic core over `ℚ × ℚ`: existence of `D > 0` and a set `T ⊆ ℚ × ℚ` hitting every
nonempty rational open rectangle such that `(p.1 - q.1)^2 + D * (p.2 - q.2)^2` is always a
rational square. -/
def H1 : Prop :=
  ∃ (D : ℕ) (T : Set (ℚ × ℚ)),
    0 < D ∧
    (∀ a b c d : ℚ, a < b → c < d →
      ∃ p ∈ T, a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d) ∧
    (∀ p ∈ T, ∀ q ∈ T, ∃ r : ℚ, (p.1 - q.1) ^ 2 + (D : ℚ) * (p.2 - q.2) ^ 2 = r ^ 2)

/-- Topological bridge: any subset of `EuclideanSpace ℝ (Fin 2)` meeting every nonempty
rational open rectangle is dense. -/
def H2 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
    (∀ a b c d : ℚ, a < b → c < d →
      ∃ x ∈ S, (a : ℝ) < x 0 ∧ x 0 < (b : ℝ) ∧ (c : ℝ) < x 1 ∧ x 1 < (d : ℝ)) →
    Dense S

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_dense_rational_distance_sets_in_the_plane.main := by
  rintro ⟨D, T, hD, hboxes, hquad⟩ hdense
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun p : ℚ × ℚ => mkPt (p.1 : ℝ) ((p.2 : ℝ) * Real.sqrt (D : ℝ))) '' T
  refine ⟨S, hdense S (quadratic_lift_boxes D hD T hboxes), ?_⟩
  rintro _ ⟨p, hpT, rfl⟩ _ ⟨q, hqT, rfl⟩ _
  obtain ⟨r, hr⟩ := hquad p hpT q hqT
  exact quadratic_lift_dist D p q r hr

end OMA.R_opg_dense_rational_distance_sets_in_the_plane_R2
