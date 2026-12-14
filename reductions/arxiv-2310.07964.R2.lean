import OMAStatements.S_arxiv_2310_07964

namespace OMA.R_arxiv_2310_07964_R2

open Pointwise OMA.S_arxiv_2310_07964

/-- Sum-product bound for intermediate exponents 1/2 <= eps < 1. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 / 2 ≤ ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
    c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card

/-- Sum-product bound for small exponents 0 < eps < 1/2. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
    c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card

private theorem sumset_card_ge (A : Finset ℤ) (hA : A.Nonempty) :
    A.card ≤ (A + A).card := by
  rcases hA with ⟨a, ha⟩
  have hsub : A.image (a + ·) ⊆ A + A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact Finset.add_mem_add ha hb
  have hcard : (A.image (a + ·)).card = A.card :=
    Finset.card_image_of_injective A (add_right_injective a)
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_07964.main := by
  intro h1 h2 ε hε
  by_cases hge1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, fun A hA => ?_⟩
    have h1le : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hrpow : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) := by
      calc (A.card : ℝ) ^ (2 - ε)
          ≤ (A.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1le (by linarith)
        _ = (A.card : ℝ) := Real.rpow_one _
    have hsum : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by exact_mod_cast sumset_card_ge A hA
    have hprod : (0 : ℝ) ≤ ((A * A).card : ℝ) := Nat.cast_nonneg _
    linarith
  · push Not at hge1
    by_cases hhalf : 1 / 2 ≤ ε
    · exact h1 ε hhalf hge1
    · push Not at hhalf
      exact h2 ε hε hhalf

end OMA.R_arxiv_2310_07964_R2
