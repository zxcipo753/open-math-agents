import FormalConjectures.ErdosProblems.«251»

/-!
# Dyadic vs Non-Dyadic Rational Dichotomy of Erdos Problem 251

Splits irrationality of the binary prime series `∑' n : ℕ, (Nat.nth Nat.Prime n) / (2 ^ n)`
into excluding dyadic rationals (`∃ k : ℕ, q.den = 2 ^ k`, terminating binary expansions)
and excluding non-dyadic rationals (`¬ ∃ k : ℕ, q.den = 2 ^ k`, eventually periodic
non-terminating binary expansions).
-/

namespace OMA.R_Erdos251_erdos_251_R4

/-- No dyadic rational (`q.den = 2 ^ k`) equals `∑' n, p_n / 2 ^ n`. -/
def H1 : Prop :=
  ∀ q : ℚ, (∃ k : ℕ, q.den = 2 ^ k) →
    (q : ℝ) ≠ ∑' n : ℕ, ((Nat.nth Nat.Prime n : ℝ) / (2 ^ n : ℝ))

/-- No non-dyadic rational (`∀ k, q.den ≠ 2 ^ k`) equals `∑' n, p_n / 2 ^ n`. -/
def H2 : Prop :=
  ∀ q : ℚ, (∀ k : ℕ, q.den ≠ 2 ^ k) →
    (q : ℝ) ≠ ∑' n : ℕ, ((Nat.nth Nat.Prime n : ℝ) / (2 ^ n : ℝ))

theorem main : H1 → H2 → type_of% @Erdos251.erdos_251 := by
  intro h1 h2
  rintro ⟨q, hq⟩
  by_cases hdy : ∃ k : ℕ, q.den = 2 ^ k
  · exact h1 q hdy hq
  · push Not at hdy
    exact h2 q hdy hq

end OMA.R_Erdos251_erdos_251_R4
