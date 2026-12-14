import FormalConjectures.ErdosProblems.«855»

/-!
# Symmetry and Quadratic-Scale Split of Erdos Problem 855

Uses symmetry of `π(x + y) ≤ π(x) + π(y)` to reduce `atTop ×ˢ atTop` to the ordered wedge
`x ≤ y`, then splits `x ≤ y` into comparable scales (`x ≤ y ≤ x^2`) and separated scales (`x^2 < y`).
-/

namespace OMA.R_Erdos855_erdos_855_R3

open Filter
open scoped Nat.Prime

/-- Comparable-scale ordered pairs `x ≤ y ≤ x^2`. -/
def H1 : Prop :=
  ∀ᶠ (xy : ℕ × ℕ) in atTop ×ˢ atTop,
    xy.1 ≤ xy.2 → xy.2 ≤ xy.1 ^ 2 → π (xy.1 + xy.2) ≤ π xy.1 + π xy.2

/-- Separated-scale ordered pairs `x^2 < y`. -/
def H2 : Prop :=
  ∀ᶠ (xy : ℕ × ℕ) in atTop ×ˢ atTop,
    xy.1 ^ 2 < xy.2 → π (xy.1 + xy.2) ≤ π xy.1 + π xy.2

theorem main : H1 → H2 → type_of% @Erdos855.erdos_855 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [Filter.eventually_prod_iff] at h1 h2 ⊢
  rcases h1 with ⟨p₁, hp₁, q₁, hq₁, h1pq⟩
  rcases h2 with ⟨p₂, hp₂, q₂, hq₂, h2pq⟩
  refine ⟨fun x => p₁ x ∧ q₁ x ∧ p₂ x ∧ q₂ x,
    hp₁.and (hq₁.and (hp₂.and hq₂)),
    fun y => p₁ y ∧ q₁ y ∧ p₂ y ∧ q₂ y,
    hp₁.and (hq₁.and (hp₂.and hq₂)), fun {x} hx {y} hy => ?_⟩
  rcases le_total x y with hxy | hyx
  · rcases le_or_gt y (x ^ 2) with hsq | hsq
    · exact h1pq hx.1 hy.2.1 hxy hsq
    · exact h2pq hx.2.2.1 hy.2.2.2 hsq
  · rw [Nat.add_comm x y, Nat.add_comm (π x) (π y)]
    rcases le_or_gt x (y ^ 2) with hsq | hsq
    · exact h1pq hy.1 hx.2.1 hyx hsq
    · exact h2pq hy.2.2.1 hx.2.2.2 hsq

end OMA.R_Erdos855_erdos_855_R3
