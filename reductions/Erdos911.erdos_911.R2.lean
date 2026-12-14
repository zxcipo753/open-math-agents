import FormalConjectures.ErdosProblems.«911»

/-!
# Bipartite vs Non-Bipartite Split of Erdos Problem 911

Splits the superlinear size-Ramsey growth conjecture into bipartite dense graphs and
non-bipartite dense graphs, combining the two superlinear witness functions via pointwise `min`.
-/

namespace OMA.R_Erdos911_erdos_911_R2

open Filter SimpleGraph

/-- Superlinear size-Ramsey bound for bipartite graphs. -/
def H1 : Prop :=
  ∃ f : ℝ → ℝ, Tendsto (fun x ↦ f x / x) atTop atTop ∧
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      G.IsBipartite → C * n ≤ (G.edgeSet.ncard : ℝ) →
        f C * G.edgeSet.ncard < (sizeRamsey G G : ℝ)

/-- Superlinear size-Ramsey bound for non-bipartite graphs. -/
def H2 : Prop :=
  ∃ f : ℝ → ℝ, Tendsto (fun x ↦ f x / x) atTop atTop ∧
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      ¬ G.IsBipartite → C * n ≤ (G.edgeSet.ncard : ℝ) →
        f C * G.edgeSet.ncard < (sizeRamsey G G : ℝ)

theorem main : H1 → H2 → type_of% @Erdos911.erdos_911 := by
  intro h1 h2
  rcases h1 with ⟨f₁, hf₁, C₁, hC₁⟩
  rcases h2 with ⟨f₂, hf₂, C₂, hC₂⟩
  refine ⟨fun x => min (f₁ x) (f₂ x), ?_, max C₁ C₂, ?_⟩
  · have hmin : Tendsto (fun x => min (f₁ x / x) (f₂ x / x)) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [hf₁.eventually_ge_atTop b, hf₂.eventually_ge_atTop b] with x hx1 hx2
      exact le_min hx1 hx2
    refine hmin.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rcases le_total (f₁ x) (f₂ x) with hle | hle
    · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle hx.le)]
    · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right hle hx.le)]
  · intro C hC n G hn hE
    have hC1 : C₁ ≤ C := le_trans (le_max_left C₁ C₂) hC
    have hC2 : C₂ ≤ C := le_trans (le_max_right C₁ C₂) hC
    by_cases hbip : G.IsBipartite
    · calc min (f₁ C) (f₂ C) * (G.edgeSet.ncard : ℝ)
          ≤ f₁ C * (G.edgeSet.ncard : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
        _ < (sizeRamsey G G : ℝ) := hC₁ C hC1 n G hn hbip hE
    · calc min (f₁ C) (f₂ C) * (G.edgeSet.ncard : ℝ)
          ≤ f₂ C * (G.edgeSet.ncard : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
        _ < (sizeRamsey G G : ℝ) := hC₂ C hC2 n G hn hbip hE

end OMA.R_Erdos911_erdos_911_R2
