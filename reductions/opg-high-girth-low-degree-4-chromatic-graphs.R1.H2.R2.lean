import OMAReductions.R_opg_high_girth_low_degree_4_chromatic_graphs_R1

/-!
# Split of `opg-high-girth-low-degree-4-chromatic-graphs.R1.H2` (`5 ≤ g`) into Girth `5` vs Girth `≥ 6`

Separates existence of `4`-regular `4`-chromatic graphs of girth `≥ g` (`5 ≤ g`) into the
girth-5 case (`g = 5`) and higher girth (`6 ≤ g`).
-/

open SimpleGraph

namespace OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1_H2_R2

/-- Existence of a `4`-regular `4`-chromatic graph of girth at least `5`. -/
def H1 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 4 ∧ G.chromaticNumber = 4 ∧ (5 : ℕ∞) ≤ G.egirth

/-- Existence of a `4`-regular `4`-chromatic graph of girth at least `g` for every `6 ≤ g`. -/
def H2 : Prop :=
  ∀ g : ℕ, 6 ≤ g → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 4 ∧ G.chromaticNumber = 4 ∧ (g : ℕ∞) ≤ G.egirth

theorem main : H1 → H2 → OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1.H2 := by
  intro h1 h2 g hg
  by_cases hg5 : g = 5
  · subst hg5; exact h1
  · exact h2 g (by omega)

end OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1_H2_R2
