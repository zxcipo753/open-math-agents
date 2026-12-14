import FormalConjectures.ErdosProblems.«238»

/-!
# Regime Split (`0 < c₁ ≤ 1` vs. `1 < c₁`) for Erdős Problem 238 (`R3`)

Splits `Erdos238.erdos_238` into:
- `H1`: small prime-run constant (`0 < c₁ ≤ 1`),
- `H2`: large prime-run constant (`1 < c₁`).
-/

namespace OMA.R_Erdos238_erdos_238_R3

open Filter Real

/-- Small-constant regime (`0 < c₁ ≤ 1`) of Erdős Problem 238. -/
def H1 : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1 → ∀ c₂ : ℕ, 0 < c₂ → ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
    c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, (f i : ℝ) ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), c₂ < primeGap (m + i.1)

/-- Large-constant regime (`1 < c₁`) of Erdős Problem 238. -/
def H2 : Prop :=
  ∀ c₁ : ℝ, 1 < c₁ → ∀ c₂ : ℕ, 0 < c₂ → ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
    c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, (f i : ℝ) ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), c₂ < primeGap (m + i.1)

theorem main : H1 → H2 → type_of% @Erdos238.erdos_238 := by
  intro h1 h2 c₁ hc₁ c₂ hc₂
  by_cases hle : c₁ ≤ 1
  · exact h1 c₁ hc₁ hle c₂ hc₂
  · exact h2 c₁ (lt_of_not_ge hle) c₂ hc₂

end OMA.R_Erdos238_erdos_238_R3
