import OMAStatements.S_arxiv_2608_16086

/-!
Reduction R2 for `arxiv-2608.16086`.

Splits coprime torus-knot parameters `0 < a < b` into:
* `H1`: `a = 1` (smooth / unibranch case);
* `H2`: `2 ≤ a` (singular torus knots).
-/

namespace OMA.R_arxiv_2608_16086_R2

open OMA.S_arxiv_2608_16086

/-- Quot-scheme product formula for `a = 1 < b`. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b →
    ∀ r : ℕ, r ≤ (1 - 1) * (b - 1) / 2 →
      ∃ j : ℕ → ℕ,
        (∀ v < 1, 0 < j v) ∧
        (∑ v ∈ Finset.range 1, j v) = 1 + b ∧
        (∀ i, 0 ≤ characterExponent 1 b j i) ∧
        ∀ k, sumCoeff 1 b r k = productCoeff 1 b j k

/-- Quot-scheme product formula for singular torus knots `2 ≤ a < b` with `gcd(a, b) = 1`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a < b → Nat.Coprime a b →
    ∀ r : ℕ, r ≤ (a - 1) * (b - 1) / 2 →
      ∃ j : ℕ → ℕ,
        (∀ v < a, 0 < j v) ∧
        (∑ v ∈ Finset.range a, j v) = a + b ∧
        (∀ i, 0 ≤ characterExponent a b j i) ∧
        ∀ k, sumCoeff a b r k = productCoeff a b j k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_16086.main := by
  intro h1 h2 a b ha hab hcop r hr
  by_cases ha1 : a = 1
  · subst ha1
    exact h1 b hab r hr
  · exact h2 a b (by omega) hab hcop r hr

end OMA.R_arxiv_2608_16086_R2
