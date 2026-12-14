import OMAStatements.S_itp_broadcast_channel

/-!
Splits the two-receiver discrete memoryless broadcast channel capacity-region equality
across binary-or-smaller input alphabets (`kX ≤ 2`, `H1`) and larger input alphabets
(`3 ≤ kX`, `H2`).
-/

namespace OMA.R_itp_broadcast_channel_R2

open OMA.S_itp_broadcast_channel

/-- Broadcast channels with input alphabet size `kX ≤ 2`. -/
def H1 : Prop :=
  ∀ (kX kY₁ kY₂ : ℕ), kX ≤ 2 → ∀ (W : Fin kX → Fin kY₁ × Fin kY₂ → ℝ), IsBC W →
    bcCapacityRegion W = martonInnerBound W

/-- Broadcast channels with input alphabet size `3 ≤ kX`. -/
def H2 : Prop :=
  ∀ (kX kY₁ kY₂ : ℕ), 3 ≤ kX → ∀ (W : Fin kX → Fin kY₁ × Fin kY₂ → ℝ), IsBC W →
    bcCapacityRegion W = martonInnerBound W

theorem main : H1 → H2 → type_of% @OMA.S_itp_broadcast_channel.main := by
  intro h1 h2 kX kY₁ kY₂ W hW
  by_cases hk : kX ≤ 2
  · exact h1 kX kY₁ kY₂ hk W hW
  · exact h2 kX kY₁ kY₂ (by omega) W hW

end OMA.R_itp_broadcast_channel_R2
