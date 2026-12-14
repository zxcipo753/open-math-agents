import FormalConjectures.ErdosProblems.«1073»

/-!
# Even-vs-Odd Cutoff Split of Erdos Problem 1073

Splits the subpolynomial bound `A x ≤ x ^ o(1)` on composite integers `u < x` dividing
`n! + 1` into even cutoffs `x` and odd cutoffs `x`, merging the two `o(1)` exponent
functions piecewise via `if Even x then o₁ x else o₂ x` and proving `o =o[atTop] 1` in `main`.
-/

namespace OMA.R_Erdos1073_erdos_1073_R3

open Filter Asymptotics Erdos1073

/-- Subpolynomial bound `A x ≤ x ^ (o₁ x)` for even cutoffs `x`. -/
def H1 : Prop :=
  ∃ o₁ : ℕ → ℝ, o₁ =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x : ℕ, Even x → A x ≤ (x : ℝ) ^ (o₁ x)

/-- Subpolynomial bound `A x ≤ x ^ (o₂ x)` for odd cutoffs `x`. -/
def H2 : Prop :=
  ∃ o₂ : ℕ → ℝ, o₂ =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x : ℕ, Odd x → A x ≤ (x : ℝ) ^ (o₂ x)

theorem main : H1 → H2 → type_of% @Erdos1073.erdos_1073 := by
  intro h1 h2
  rcases h1 with ⟨o₁, ho₁, hev⟩
  rcases h2 with ⟨o₂, ho₂, hodd⟩
  refine ⟨fun x => if Even x then o₁ x else o₂ x, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff] at ho₁ ho₂ ⊢
    intro c hc
    filter_upwards [ho₁ hc, ho₂ hc] with x hx1 hx2
    split_ifs
    · exact hx1
    · exact hx2
  · intro x
    dsimp only
    split_ifs with hx
    · exact hev x hx
    · exact hodd x (Nat.not_even_iff_odd.mp hx)

end OMA.R_Erdos1073_erdos_1073_R3
