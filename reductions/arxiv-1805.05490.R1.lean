import OMAStatements.S_arxiv_1805_05490
import Mathlib

namespace OMA.R_arxiv_1805_05490_R1

open MeasureTheory Set OMA.S_arxiv_1805_05490
open scoped BigOperators

/-- Even-face-degree periodic torus maps: the bipyramid volume is bounded above by
`2π` times the dimer Mahler measure. -/
def H1 : Prop :=
  ∀ (V E F : Type) [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F],
    ∀ (G : PeriodicMap V E F) (row : E ≃ V ⊕ F), G.Valid →
      (∀ f : F, Even (Finset.univ.filter fun d => G.face d = f).card) →
      G.totalVolume ≤ 2 * Real.pi * G.dimerMeasure row

/-- Periodic torus maps containing at least one odd-degree face: the bipyramid volume is
bounded above by `2π` times the dimer Mahler measure. -/
def H2 : Prop :=
  ∀ (V E F : Type) [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F],
    ∀ (G : PeriodicMap V E F) (row : E ≃ V ⊕ F), G.Valid →
      (∃ f : F, ¬ Even (Finset.univ.filter fun d => G.face d = f).card) →
      G.totalVolume ≤ 2 * Real.pi * G.dimerMeasure row

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1805_05490.main := by
  classical
  intro h1 h2 V E F _ _ _ _ G row hval
  by_cases heven : ∀ f : F, Even (Finset.univ.filter fun d => G.face d = f).card
  · exact h1 V E F G row hval heven
  · push Not at heven
    exact h2 V E F G row hval heven

end OMA.R_arxiv_1805_05490_R1
