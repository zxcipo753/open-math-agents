import OMAStatements.S_burdzy_efficient_coupling_acute_triangles

/-!
# Vertex Distinctness Extraction and Isosceles vs. Scalene Split for `burdzy-efficient-coupling-acute-triangles`

Unconditionally proves that every acute triangle `v : Fin 3 → Plane` (`IsAcute v`) has pairwise
distinct vertices (`∀ i j, i ≠ j → v i ≠ v j`), since equal vertices would force a vanishing
inner product `⟪v j - v i, v k - v i⟫ = 0`.

Splits the acute-triangle efficient reflected Brownian coupling conjecture cleanly by triangle
symmetry into:
- `H1`: isosceles acute triangles (including equilateral triangles, where two sides have equal length);
- `H2`: scalene acute triangles (all three side lengths pairwise distinct).
-/

namespace OMA.R_burdzy_efficient_coupling_acute_triangles_R2

open MeasureTheory ProbabilityTheory Filter OMA.S_burdzy_efficient_coupling_acute_triangles
open scoped BigOperators NNReal RealInnerProductSpace

private lemma distinct_of_isAcute {v : Fin 3 → Plane} (h : IsAcute v) :
    ∀ i j : Fin 3, i ≠ j → v i ≠ v j := by
  intro i j hij heq
  have hk : ∃ k : Fin 3, i ≠ k ∧ j ≠ k :=
    (by decide : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, a ≠ k ∧ b ≠ k) i j hij
  obtain ⟨k, hik, hjk⟩ := hk
  have hpos := h i j k hij hik hjk
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Isosceles (including equilateral) acute triangles with pairwise distinct vertices. -/
def H1 : Prop :=
  ∀ v : Fin 3 → Plane, IsAcute v → (∀ i j, i ≠ j → v i ≠ v j) →
    (dist (v 0) (v 1) = dist (v 1) (v 2) ∨
     dist (v 1) (v 2) = dist (v 2) (v 0) ∨
     dist (v 2) (v 0) = dist (v 0) (v 1)) →
    let K := convexHull ℝ (Set.range v)
    ∃ n : Fin 3 → Plane, InwardNormals v n ∧
      ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
          IsProbabilityMeasure μ ∧
          ∃ (B W X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → Fin 3 → StieltjesFunction ℝ),
            IsPlanarBrownian μ B ∧ IsPlanarBrownian μ W ∧
            (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
            (∀ᵐ ω ∂μ,
              Reflects v n x (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
              Reflects v n y (fun t => W t ω) (fun t => Y t ω) (Ly ω) ∧
              ∃ t, X t ω = Y t ω) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
              μ {ω | ∀ s ≤ t, X s ω ≠ Y s ω} ≤
                ENNReal.ofReal (Real.exp (-(neumannGap (interior K) - ε) * (t : ℝ)))

/-- Scalene acute triangles (all three side lengths pairwise distinct). -/
def H2 : Prop :=
  ∀ v : Fin 3 → Plane, IsAcute v → (∀ i j, i ≠ j → v i ≠ v j) →
    (dist (v 0) (v 1) ≠ dist (v 1) (v 2) ∧
     dist (v 1) (v 2) ≠ dist (v 2) (v 0) ∧
     dist (v 2) (v 0) ≠ dist (v 0) (v 1)) →
    let K := convexHull ℝ (Set.range v)
    ∃ n : Fin 3 → Plane, InwardNormals v n ∧
      ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
          IsProbabilityMeasure μ ∧
          ∃ (B W X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → Fin 3 → StieltjesFunction ℝ),
            IsPlanarBrownian μ B ∧ IsPlanarBrownian μ W ∧
            (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
            (∀ᵐ ω ∂μ,
              Reflects v n x (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
              Reflects v n y (fun t => W t ω) (fun t => Y t ω) (Ly ω) ∧
              ∃ t, X t ω = Y t ω) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
              μ {ω | ∀ s ≤ t, X s ω ≠ Y s ω} ≤
                ENNReal.ofReal (Real.exp (-(neumannGap (interior K) - ε) * (t : ℝ)))

theorem main :
    H1 → H2 → type_of% @OMA.S_burdzy_efficient_coupling_acute_triangles.main := by
  intro h1 h2 v hv
  have hdist : ∀ i j, i ≠ j → v i ≠ v j := distinct_of_isAcute hv
  by_cases hiso :
      dist (v 0) (v 1) = dist (v 1) (v 2) ∨
      dist (v 1) (v 2) = dist (v 2) (v 0) ∨
      dist (v 2) (v 0) = dist (v 0) (v 1)
  · exact h1 v hv hdist hiso
  · push Not at hiso
    exact h2 v hv hdist hiso

end OMA.R_burdzy_efficient_coupling_acute_triangles_R2
