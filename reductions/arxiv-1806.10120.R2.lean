import OMAStatements.S_arxiv_1806_10120

/-!
Reduction R2 for `arxiv-1806.10120`.

Decouples the tent-form MLE characterization for the two shape-constrained density classes:
* `H1`: MTP2 densities (`MLEHasTentForm X w IsMTP2`);
* `H2`: log-L-natural concave densities (`MLEHasTentForm X w IsLogLNaturalConcave`).
-/

namespace OMA.R_arxiv_1806_10120_R2

open MeasureTheory OMA.S_arxiv_1806_10120
open scoped BigOperators

/-- Tent-form characterization of the MTP2 maximum likelihood estimator. -/
def H1 : Prop :=
  ∀ (d n : ℕ) (X : Fin n → Space d) (w : Fin n → ℝ),
    (∀ i, 0 < w i) → (∑ i, w i) = 1 → MLEHasTentForm X w IsMTP2

/-- Tent-form characterization of the log-L-natural concave maximum likelihood estimator. -/
def H2 : Prop :=
  ∀ (d n : ℕ) (X : Fin n → Space d) (w : Fin n → ℝ),
    (∀ i, 0 < w i) → (∑ i, w i) = 1 → MLEHasTentForm X w IsLogLNaturalConcave

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1806_10120.main := by
  intro h1 h2 d n X w hw hsum
  exact ⟨h1 d n X w hw hsum, h2 d n X w hw hsum⟩

end OMA.R_arxiv_1806_10120_R2
