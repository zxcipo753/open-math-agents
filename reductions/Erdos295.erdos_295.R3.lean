import FormalConjectures.ErdosProblems.«295»

/-!
# Even-vs-Odd Subsequence Split of Erdos Problem 295

Splits divergence `k(N) - (e - 1) * N → ∞` into the even subsequence `N = 2m` and the
odd subsequence `N = 2m + 1`.
-/

namespace OMA.R_Erdos295_erdos_295_R3

open Filter Erdos295
open scoped Real

/-- Divergence along even indices `N = 2 * m`. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ => (k (2 * m) : ℝ) - (rexp 1 - 1) * (2 * m : ℕ)) atTop atTop

/-- Divergence along odd indices `N = 2 * m + 1`. -/
def H2 : Prop :=
  Tendsto (fun m : ℕ => (k (2 * m + 1) : ℝ) - (rexp 1 - 1) * (2 * m + 1 : ℕ)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos295.erdos_295 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [tendsto_atTop] at h1 h2 ⊢
  intro b
  have hb1 := h1 b
  have hb2 := h2 b
  rw [Filter.eventually_atTop] at hb1 hb2
  rcases hb1 with ⟨M₁, hM₁⟩
  rcases hb2 with ⟨M₂, hM₂⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max M₁ M₂ + 1, fun N hN => ?_⟩
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm]
    exact hM₁ m (by omega)
  · exact hM₂ m (by omega)

end OMA.R_Erdos295_erdos_295_R3
