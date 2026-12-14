import OMAStatements.S_erdos_529

/-!
Separates the planar divergence (`k = 2`) from the higher-dimensional `O(√n)` upper bounds
split across odd (`k ≥ 3`) and even (`k ≥ 4`) dimensions.
-/

namespace OMA.R_erdos_529_R3

open Filter OMA.S_erdos_529

/-- Planar self-avoiding walk divergence `d 2 n / √n → ∞`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ ↦ d 2 n / Real.sqrt n) atTop atTop

/-- Odd dimensions `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k ≥ 3, Odd k → (fun n : ℕ ↦ d k n) =O[atTop] (fun n : ℕ ↦ Real.sqrt n)

/-- Even dimensions `k ≥ 4`. -/
def H3 : Prop :=
  ∀ k ≥ 4, Even k → (fun n : ℕ ↦ d k n) =O[atTop] (fun n : ℕ ↦ Real.sqrt n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_529.main := by
  intro h1 h2 h3
  refine ⟨h1, fun k hk => ?_⟩
  rcases Nat.even_or_odd k with hev | hodd
  · have ⟨_m_eo, _hm_eo⟩ := hev
    exact h3 k (by omega) hev
  · have ⟨_m_eo, _hm_eo⟩ := hodd
    exact h2 k hk hodd

end OMA.R_erdos_529_R3
