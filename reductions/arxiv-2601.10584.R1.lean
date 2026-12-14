import OMAStatements.S_arxiv_2601_10584

/-!
Reduction R1 for `arxiv-2601.10584`.

Separates the Zalcman inequality from its Koebe-function rigidity characterization:
* `H1`: the coefficient bound `‖a_n² - a_{2n-1}‖ ≤ (n - 1)²` for `n ≥ 3`;
* `H2`: equality `‖a_n² - a_{2n-1}‖ = (n - 1)²` forces `f` to be a rotated Koebe function.
-/

namespace OMA.R_arxiv_2601_10584_R1

open OMA.S_arxiv_2601_10584

/-- Zalcman coefficient inequality `‖a_n² - a_{2n-1}‖ ≤ (n - 1)²` for `n ≥ 3`. -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f disk → Set.InjOn f disk →
    f 0 = 0 → deriv f 0 = 1 →
    ∀ n : ℕ, 3 ≤ n →
      ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ ≤ ((n : ℝ) - 1) ^ 2

/-- Extremal characterization: equality forces a rotated Koebe function on `disk`. -/
def H2 : Prop :=
  ∀ f : ℂ → ℂ,
    AnalyticOnNhd ℂ f disk → Set.InjOn f disk →
    f 0 = 0 → deriv f 0 = 1 →
    ∀ n : ℕ, 3 ≤ n →
      ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ = ((n : ℝ) - 1) ^ 2 →
      ∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_10584.main := by
  intro h1 h2 f hana hinj h0 hd n hn
  exact ⟨h1 f hana hinj h0 hd n hn, h2 f hana hinj h0 hd n hn⟩

end OMA.R_arxiv_2601_10584_R1
