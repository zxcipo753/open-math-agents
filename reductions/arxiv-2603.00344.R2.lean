import OMAStatements.S_arxiv_2603_00344

/-!
Reduction R2 for `arxiv-2603.00344`.

Splits supercritical Bienayme-Galton-Watson offspring laws satisfying `μ 0 ≠ 0 ∨ μ 1 ≠ 0` into:
* `H1`: laws allowing leaves / extinction (`μ 0 ≠ 0`);
* `H2`: laws with no leaves (`μ 0 = 0`) and positive probability of a single child (`μ 1 ≠ 0`).
-/

namespace OMA.R_arxiv_2603_00344_R2

open MeasureTheory OMA.S_arxiv_2603_00344

/-- Annealed return probability decay constant when leaves occur (`μ 0 ≠ 0`). -/
def H1 : Prop :=
  ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ENNReal) * μ k) < ⊤ →
    1 < (∑' k : ℕ, (k : ENNReal) * μ k) →
    μ 0 ≠ 0 →
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ =>
          -Real.log (annealedReturn μ (2 * n)) / (2 * (n : ℝ)) ^ ((1 : ℝ) / 3))
        Filter.atTop (nhds c)

/-- Annealed return probability decay constant when `μ 0 = 0` and `μ 1 ≠ 0`. -/
def H2 : Prop :=
  ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ENNReal) * μ k) < ⊤ →
    1 < (∑' k : ℕ, (k : ENNReal) * μ k) →
    μ 0 = 0 → μ 1 ≠ 0 →
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ =>
          -Real.log (annealedReturn μ (2 * n)) / (2 * (n : ℝ)) ^ ((1 : ℝ) / 3))
        Filter.atTop (nhds c)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_00344.main := by
  intro h1 h2 μ hfin hmean h01
  by_cases h0 : μ 0 = 0
  · rcases h01 with hne | h1ne
    · exact absurd h0 hne
    · exact h2 μ hfin hmean h0 h1ne
  · exact h1 μ hfin hmean h0

end OMA.R_arxiv_2603_00344_R2
