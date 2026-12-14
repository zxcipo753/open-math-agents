import OMAStatements.S_arxiv_2505_04543

namespace OMA.R_arxiv_2505_04543_R2

open OMA.S_arxiv_2505_04543

/-- Unique-neighborhood-color conjecture for h = 1 (proper coloring with Delta + 1 colors). -/
def H1 : Prop :=
  ∃ Δ₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      ∃ c : G.Coloring (Fin (1 * G.maxDegree + 1)), ∀ v : V,
        min 1 (G.degree v) ≤
          (Finset.univ.filter (fun col : Fin (1 * G.maxDegree + 1) =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card

/-- Unique-neighborhood-color conjecture for h >= 2. -/
def H2 : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∃ Δ₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)), ∀ v : V,
        min h (G.degree v) ≤
          (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_04543.main := by
  intro h1 h2 h hh
  by_cases hh1 : h = 1
  · subst hh1
    exact h1
  · exact h2 h (by omega)

end OMA.R_arxiv_2505_04543_R2
