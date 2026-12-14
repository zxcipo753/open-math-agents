import FormalConjectures.ErdosProblems.«1060»

/-!
# Even-vs-Odd Exponent-Envelope Split of Erdos Problem 1060 (Part i)

Splits the sub-`n^(o(1/log log n))` multiplicity bound on solutions to `k * σ(k) = n` into
even `n` and odd `n`, combining the two `o(1 / log log n)` exponent functions via pointwise
`max` and proving `max h₁ h₂ =o[atTop] g` in `main`.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R3

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma

/-- Sub-`n^(o(1 / log log n))` bound for even `n`. -/
def H1 : Prop :=
  ∃ h : ℕ → ℝ, h =o[atTop] (fun n ↦ 1 / log (log n)) ∧
    ∀ᶠ n : ℕ in atTop, Even n → (#{k ≤ n | k * σ 1 k = n} : ℝ) ≤ (n : ℝ) ^ h n

/-- Sub-`n^(o(1 / log log n))` bound for odd `n`. -/
def H2 : Prop :=
  ∃ h : ℕ → ℝ, h =o[atTop] (fun n ↦ 1 / log (log n)) ∧
    ∀ᶠ n : ℕ in atTop, Odd n → (#{k ≤ n | k * σ 1 k = n} : ℝ) ≤ (n : ℝ) ^ h n

private lemma isLittleO_max {f₁ f₂ g : ℕ → ℝ}
    (hf₁ : f₁ =o[atTop] g) (hf₂ : f₂ =o[atTop] g) :
    (fun n => max (f₁ n) (f₂ n)) =o[atTop] g := by
  rw [Asymptotics.isLittleO_iff] at hf₁ hf₂ ⊢
  intro c hc
  filter_upwards [hf₁ hc, hf₂ hc] with n hn1 hn2
  rcases le_total (f₁ n) (f₂ n) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

theorem main : H1 → H2 → type_of% @Erdos1060.erdos_1060.parts.i := by
  intro h1 h2
  rcases h1 with ⟨f₁, hf₁, hev⟩
  rcases h2 with ⟨f₂, hf₂, hodd⟩
  refine ⟨fun n => max (f₁ n) (f₂ n), isLittleO_max hf₁ hf₂, ?_⟩
  filter_upwards [hev, hodd, eventually_ge_atTop 1] with n hn1 hn2 hn_ge
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  rcases Nat.even_or_odd n with he | ho
  · exact le_trans (hn1 he) (Real.rpow_le_rpow_of_exponent_le hn1_real (le_max_left _ _))
  · exact le_trans (hn2 ho) (Real.rpow_le_rpow_of_exponent_le hn1_real (le_max_right _ _))

end OMA.R_Erdos1060_erdos_1060_parts_i_R3
