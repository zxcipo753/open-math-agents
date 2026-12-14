import FormalConjectures.ErdosProblems.«706»

/-!
# Small vs Large Point-Set Split of Erdos Problem 706

Splits the polynomial-in-`r` chromatic number bound for planar `r`-distance graphs into
point configurations with `P.card ≤ r ^ 2` and point configurations with `r ^ 2 < P.card`,
combining the two exponents via `max`.
-/

namespace OMA.R_Erdos706_erdos_706_R2

open Filter
open scoped EuclideanGeometry

/-- Small point configurations `P.card ≤ r ^ 2`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (P : Finset ℝ²) (A : Finset ℝ), A.card = r →
    (∀ a ∈ A, 0 < a) → P.card ≤ r ^ 2 →
      (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).chromaticNumber ≤ (r ^ C : ℕ)

/-- Large point configurations `r ^ 2 < P.card`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (P : Finset ℝ²) (A : Finset ℝ), A.card = r →
    (∀ a ∈ A, 0 < a) → r ^ 2 < P.card →
      (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).chromaticNumber ≤ (r ^ C : ℕ)

theorem main : H1 → H2 → type_of% @Erdos706.erdos_706 := by
  intro h1 h2
  rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_ge_atTop 1] with r hr1 hr2 hr_pos P A hcard hpos
  rcases le_or_gt P.card (r ^ 2) with hle | hgt
  · exact le_trans (hr1 P A hcard hpos hle)
      (by exact_mod_cast Nat.pow_le_pow_right hr_pos (le_max_left C₁ C₂))
  · exact le_trans (hr2 P A hcard hpos hgt)
      (by exact_mod_cast Nat.pow_le_pow_right hr_pos (le_max_right C₁ C₂))

end OMA.R_Erdos706_erdos_706_R2
