import OMAStatements.S_mo_211376

/-!
# Reduce mo-211376 by splitting rotation-invariant simplex measure minimization by dimension n

Splits the minimality of the regular simplex among equal-inradius simplices centered at the
origin under rotation-invariant measures into `n = 1` (`H1`), `n = 2` (`H2`), and `n ≥ 3` (`H3`).
-/

namespace OMA.R_mo_211376_R2

open OMA.S_mo_211376

/-- Dimension `n = 1` case of rotation-invariant measure minimization by equilateral simplices. -/
def H1 : Prop :=
  ∀ (μ : MeasureTheory.Measure (Space 1))
    (regular other : Affine.Simplex ℝ (Space 1) 1),
    RotationInvariant μ → regular.Equilateral → regular.incenter = 0 → other.incenter = 0 →
    regular.inradius = other.inradius → μ regular.closedInterior ≤ μ other.closedInterior

/-- Dimension `n = 2` (planar triangle) case of rotation-invariant measure minimization. -/
def H2 : Prop :=
  ∀ (μ : MeasureTheory.Measure (Space 2))
    (regular other : Affine.Simplex ℝ (Space 2) 2),
    RotationInvariant μ → regular.Equilateral → regular.incenter = 0 → other.incenter = 0 →
    regular.inradius = other.inradius → μ regular.closedInterior ≤ μ other.closedInterior

/-- Higher-dimensional case `n ≥ 3` of rotation-invariant measure minimization by regular simplices. -/
def H3 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (μ : MeasureTheory.Measure (Space n))
    (regular other : Affine.Simplex ℝ (Space n) n),
    RotationInvariant μ → regular.Equilateral → regular.incenter = 0 → other.incenter = 0 →
    regular.inradius = other.inradius → μ regular.closedInterior ≤ μ other.closedInterior

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_211376.main := by
  intro h1 h2 h3 n hnz μ reg oth hrot heq hri hoi hrad
  have hpos : 0 < n := Nat.pos_of_ne_zero hnz.out
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 μ reg oth hrot heq hri hoi hrad
  · by_cases hn2 : n = 2
    · subst hn2
      exact h2 μ reg oth hrot heq hri hoi hrad
    · exact h3 n (by omega) μ reg oth hrot heq hri hoi hrad

end OMA.R_mo_211376_R2
