import OMAStatements.S_arxiv_2504_03562

namespace OMA.R_arxiv_2504_03562_R2

open OMA.S_arxiv_2504_03562
open Set MeasureTheory
open scoped ContDiff SchwartzMap ComplexConjugate

def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω →
    IsConnected Ω → Bornology.IsBounded Ω → pseudoconvex Ω → dfIndexOne Ω →
    ∀ s : ℝ, 0 ≤ s →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Form n) (B : ℝ), squareIntegrableForm Ω 1 f →
      0 < B → sobolevBound Ω s f B →
      ∃ u : Form n, neumannSolution Ω 1 f u ∧ sobolevBound Ω s u (C * B)

def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ Ω : Set (E n), IsOpen Ω →
    IsConnected Ω → Bornology.IsBounded Ω → pseudoconvex Ω → dfIndexOne Ω →
    ∀ q : ℕ, 2 ≤ q → q ≤ n → ∀ s : ℝ, 0 ≤ s →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Form n) (B : ℝ), squareIntegrableForm Ω q f →
      0 < B → sobolevBound Ω s f B →
      ∃ u : Form n, neumannSolution Ω q f u ∧ sobolevBound Ω s u (C * B)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_03562.main := by
  intro hq1 hq2 n hn Ω hopen hconn hbd hpseudo hdf q hq1' hqn s hs
  by_cases h1 : q = 1
  · subst h1
    exact hq1 n hn Ω hopen hconn hbd hpseudo hdf s hs
  · exact hq2 n (by omega) Ω hopen hconn hbd hpseudo hdf q (by omega) hqn s hs

end OMA.R_arxiv_2504_03562_R2
