import OMAStatements.S_wp_caratheodory_conjecture

/-!
# Strict vs. Non-Strict Convexity Split for the Carathéodory Umbilic Conjecture (`wp-caratheodory-conjecture.R2`)

Splits compact `C²` convex bodies `K ⊆ ℝ³` with nonempty interior into:
- `H1`: strictly convex bodies (midpoints of distinct boundary points lie in `interior K`),
- `H2`: non-strictly-convex bodies (containing a nontrivial boundary line segment).
-/

open OMA.S_wp_caratheodory_conjecture

namespace OMA.R_wp_caratheodory_conjecture_R2

/-- Strictly convex `C²` bodies in `ℝ³` have at least two umbilical points. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x ∈ frontier K, ∀ y ∈ frontier K, x ≠ y → (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior K) →
    (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) →
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q

/-- Non-strictly-convex `C²` bodies in `ℝ³` have at least two umbilical points. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∃ x ∈ frontier K, ∃ y ∈ frontier K, x ≠ y ∧ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∉ interior K) →
    (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) →
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q

theorem main : H1 → H2 → type_of% @OMA.S_wp_caratheodory_conjecture.main := by
  intro h1 h2 K hcomp hconv hint hchart
  by_cases hstrict : ∀ x ∈ frontier K, ∀ y ∈ frontier K, x ≠ y →
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior K
  · exact h1 K hcomp hconv hint hstrict hchart
  · push Not at hstrict
    exact h2 K hcomp hconv hint hstrict hchart

end OMA.R_wp_caratheodory_conjecture_R2
