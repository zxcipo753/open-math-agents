import FormalConjectures.ErdosProblems.«420»

/-!
# Even-vs-Odd Factorial-Shift Split of Erdos Problem 420 (Part i)

Splits the eventual divergence `F (fun m => log m ^ C) n → ∞` for large `C` into
even `n = 2 * k` and odd `n = 2 * k + 1`.
-/

namespace OMA.R_Erdos420_erdos_420_parts_i_R3

open Filter Erdos420

/-- Divergence along even indices `n = 2 * k` for all large `C`. -/
def H1 : Prop :=
  ∀ᶠ C : ℝ in atTop, Tendsto (fun k : ℕ => F (fun m ↦ Real.log m ^ C) (2 * k)) atTop atTop

/-- Divergence along odd indices `n = 2 * k + 1` for all large `C`. -/
def H2 : Prop :=
  ∀ᶠ C : ℝ in atTop, Tendsto (fun k : ℕ => F (fun m ↦ Real.log m ^ C) (2 * k + 1)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos420.erdos_420.parts.i := by
  intro h1 h2
  filter_upwards [h1, h2] with C hC1 hC2
  rw [tendsto_atTop] at hC1 hC2 ⊢
  intro b
  have hb1 := hC1 b
  have hb2 := hC2 b
  rw [Filter.eventually_atTop] at hb1 hb2
  rcases hb1 with ⟨M₁, hM₁⟩
  rcases hb2 with ⟨M₂, hM₂⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max M₁ M₂ + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k + k = 2 * k := by omega
    rw [hk]
    exact hM₁ k (by omega)
  · exact hM₂ k (by omega)

end OMA.R_Erdos420_erdos_420_parts_i_R3
