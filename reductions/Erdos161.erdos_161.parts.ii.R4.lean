import FormalConjectures.ErdosProblems.«161»

/-!
# Anchor-at-`1/4` Transitivity Reduction for Erdős Problem 161 Part (ii) (`R4`)

Unconditionally uses the equivalence-relation properties of `Asymptotics.IsTheta` (`trans` and
`symm`) to anchor all pairs `(α, β) ∈ (0, 1/2)^2` at the midpoint `1 / 4`, collapsing the
two-parameter comparison to two one-parameter subintervals:
- `H1`: Lower density half `0 < α ≤ 1 / 4` vs. `1 / 4`.
- `H2`: Upper density half `1 / 4 < α < 1 / 2` vs. `1 / 4`.
-/

namespace OMA.R_Erdos161_erdos_161_parts_ii_R4

open Filter Asymptotics

/-- Lower half `(0, 1 / 4]` is asymptotically Θ-equivalent to the anchor `1 / 4`. -/
def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ α : ℝ, 0 < α → α ≤ 1 / 4 →
    (fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t (1 / 4) : ℝ))

/-- Upper half `(1 / 4, 1 / 2)` is asymptotically Θ-equivalent to the anchor `1 / 4`. -/
def H2 : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ α : ℝ, 1 / 4 < α → α < 1 / 2 →
    (fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t (1 / 4) : ℝ))

theorem main : H1 → H2 → type_of% @Erdos161.erdos_161.parts.ii := by
  intro h1 h2 t ht α β hα0 hα1 hβ0 hβ1
  have hAnchor : ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t γ : ℝ)) =Θ[atTop]
        (fun n ↦ (Hypergraph.balancedColoringThreshold n t (1 / 4) : ℝ)) := by
    intro γ hγ0 hγ1
    by_cases hle : γ ≤ 1 / 4
    · exact h1 t ht γ hγ0 hle
    · exact h2 t ht γ (lt_of_not_ge hle) hγ1
  exact (hAnchor α hα0 hα1).trans (hAnchor β hβ0 hβ1).symm

end OMA.R_Erdos161_erdos_161_parts_ii_R4
