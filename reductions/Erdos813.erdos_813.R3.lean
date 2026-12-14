import FormalConjectures.ErdosProblems.«813»

/-!
# Decoupling Lower and Upper Exponent Improvements in Erdos Problem 813

Separates the lower-bound exponent improvement `n^(1/3 + c₁) =O h(n)` from the
upper-bound exponent improvement `h(n) =O n^(1/2 - c₂)`.
-/

namespace OMA.R_Erdos813_erdos_813_R3

open Filter Erdos813

/-- Polynomial lower-bound improvement above `n^(1/3)`. -/
def H1 : Prop :=
  ∃ c₁ > (0 : ℝ),
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 + c₁ : ℝ)) =O[atTop] (fun n ↦ (h n : ℝ))

/-- Polynomial upper-bound improvement below `n^(1/2)`. -/
def H2 : Prop :=
  ∃ c₂ > (0 : ℝ),
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (1 / 2 - c₂ : ℝ))

theorem main : H1 → H2 → type_of% @Erdos813.erdos_813 := by
  intro h1 h2
  rcases h1 with ⟨c₁, hc₁, hlo⟩
  rcases h2 with ⟨c₂, hc₂, hhi⟩
  exact ⟨c₁, hc₁, c₂, hc₂, hlo, hhi⟩

end OMA.R_Erdos813_erdos_813_R3
