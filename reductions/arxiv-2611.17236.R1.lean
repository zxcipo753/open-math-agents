import OMAStatements.S_arxiv_2611_17236

namespace OMA.R_arxiv_2611_17236_R1

open OMA.S_arxiv_2611_17236 Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Two independent permutations have asymptotically matching scaled
remainders. This estimate involves no proposed centering constant. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → 0 < deriv logLaplace θ →
    θ * deriv logLaplace θ - logLaplace θ = 1 →
    0 < deriv (deriv logLaplace) θ →
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      (((Finset.univ : Finset (Perm n × Perm n)).filter fun p =>
        δ ≤ |scaledRemainder θ p.1 - scaledRemainder θ p.2|).card : ℝ) /
          (Fintype.card (Perm n) : ℝ) ^ 2) atTop (𝓝 0)

/-- The survival exponent locates a point in the support of every
subsequential limit, with a positive mass bound for each fixed radius. -/
def H2 : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : NNReal → Ω → ℝ) (W : NNReal → Ω' → ℝ),
    IsBrownianReal B μ → IsBrownianReal W ν →
    ∀ θ : ℝ, 0 < θ → 0 < deriv logLaplace θ →
      θ * deriv logLaplace θ - logLaplace θ = 1 →
      0 < deriv (deriv logLaplace) θ →
      ∀ g : ℝ, HasSurvivalExponent μ ν B W
        (1 / (θ * Real.sqrt (deriv (deriv logLaplace) θ))) g →
        ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
          a * (Fintype.card (Perm n) : ℝ) ≤
            ((Finset.univ.filter fun π : Perm n =>
              |scaledRemainder θ π - (1 / 2 + 2 * g) / θ| < δ).card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_17236.main := by
  intro pairs locate Ω Ω' _ _ μ ν _ _ B W hb hw θ ht hd he hdd g hg ε hε
  have hp := half_pos hε
  obtain ⟨a, ha, mass⟩ := locate Ω Ω' μ ν B W hb hw θ ht hd he hdd g hg _ hp
  have limit := (pairs θ ht hd he hdd _ hp).div_const a
  rw [zero_div] at limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit ?_ ?_
  · exact Eventually.of_forall fun n => by unfold errorProbability; positivity
  filter_upwards [mass] with n hn
  let c := (1 / 2 + 2 * g) / θ
  let S := Finset.univ.filter fun π : Perm n => ε ≤ |scaledRemainder θ π - c|
  let T := Finset.univ.filter fun π : Perm n => |scaledRemainder θ π - c| < ε / 2
  let D := (Finset.univ : Finset (Perm n × Perm n)).filter fun p =>
    ε / 2 ≤ |scaledRemainder θ p.1 - scaledRemainder θ p.2|
  have sub : S ×ˢ T ⊆ D := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ε / 2 ≤ |scaledRemainder θ x - scaledRemainder θ y|
    linarith [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2,
      abs_sub_le (scaledRemainder θ x) (scaledRemainder θ y) c]
  have card := Finset.card_le_card sub
  rw [Finset.card_product] at card
  let N := (Fintype.card (Perm n) : ℝ)
  have pos : 0 < N := by unfold N; positivity
  have bound : (S.card : ℝ) * (a * N) ≤ D.card :=
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg S.card)).trans
      (by exact_mod_cast card)
  change (S.card : ℝ) / N ≤ (D.card : ℝ) / N ^ 2 / a
  rw [div_div, div_le_div_iff₀ pos (by positivity)]
  linarith [mul_le_mul_of_nonneg_right bound pos.le]

end OMA.R_arxiv_2611_17236_R1
