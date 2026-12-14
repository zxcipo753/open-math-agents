import OMAStatements.S_arxiv_2303_12046
import Mathlib

/-!
# Bipartite vs Non-Bipartite Pattern Split of Random-Graph Saturation (arxiv-2303.12046)

Splits the linear-saturation probability threshold for pattern graphs `F` containing a
triangle-free edge into bipartite patterns `F.IsBipartite` and non-bipartite patterns.
-/

namespace OMA.R_arxiv_2303_12046_R2

open OMA.S_arxiv_2303_12046

/-- Bipartite pattern graphs `F` with a triangle-free edge. -/
def H1 : Prop :=
  ∀ (k : ℕ) (F : SimpleGraph (Fin k)), F.IsBipartite →
    (∃ u v, F.Adj u v ∧ ∀ w, ¬ (F.Adj u w ∧ F.Adj v w)) →
    ∀ p : ℝ, 0 < p → p < 1 →
    ∃ C : ℕ, Filter.Tendsto
      (fun n : ℕ => prob n p {G | sat F G ≤ C * n}) Filter.atTop (nhds 1)

/-- Non-bipartite pattern graphs `F` with a triangle-free edge. -/
def H2 : Prop :=
  ∀ (k : ℕ) (F : SimpleGraph (Fin k)), ¬ F.IsBipartite →
    (∃ u v, F.Adj u v ∧ ∀ w, ¬ (F.Adj u w ∧ F.Adj v w)) →
    ∀ p : ℝ, 0 < p → p < 1 →
    ∃ C : ℕ, Filter.Tendsto
      (fun n : ℕ => prob n p {G | sat F G ≤ C * n}) Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_12046.main := by
  intro h1 h2 k F hedge p hp0 hp1
  by_cases hbip : F.IsBipartite
  · exact h1 k F hbip hedge p hp0 hp1
  · exact h2 k F hbip hedge p hp0 hp1

end OMA.R_arxiv_2303_12046_R2
