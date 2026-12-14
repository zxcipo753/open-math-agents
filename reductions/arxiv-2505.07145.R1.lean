import OMAStatements.S_arxiv_2505_07145
import Mathlib

namespace OMA.R_arxiv_2505_07145_R1

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2505_07145
open scoped NNReal ENNReal

/-- Infinite-mean animal-law regime (`∑ |A| w(o, A) = ∞`): positive percolation probability at
every positive intensity for nonamenable unimodular transitive graphs. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (Γ : Subgroup (Equiv.Perm V)) (o : V),
    Infinite V → G.Connected → (∀ x, (G.neighborSet x).Finite) →
    (∀ (g : Γ) (x y : V), G.Adj (g.val x) (g.val y) ↔ G.Adj x y) →
    (∀ x y : V, ∃ g : Γ, g.val x = y) → Unimodular Γ → Nonamenable G →
    ∀ w : V → Finset V → ℝ≥0, AnimalLaws (G := G) Γ w →
      (∑' A : Finset V, (A.card : ℝ≥0∞) * (w o A : ℝ≥0∞)) = ∞ →
      ∀ intensity : ℝ≥0, 0 < intensity →
        0 < zoo w intensity {N | ∃ C : (G.induce (occupied N)).ConnectedComponent,
          C.supp.Infinite}

/-- Finite-mean, infinite-second-moment regime (`∑ |A| w(o, A) < ∞` and `∑ |A|² w(o, A) = ∞`):
positive percolation probability at every positive intensity for nonamenable unimodular
transitive graphs. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (Γ : Subgroup (Equiv.Perm V)) (o : V),
    Infinite V → G.Connected → (∀ x, (G.neighborSet x).Finite) →
    (∀ (g : Γ) (x y : V), G.Adj (g.val x) (g.val y) ↔ G.Adj x y) →
    (∀ x y : V, ∃ g : Γ, g.val x = y) → Unimodular Γ → Nonamenable G →
    ∀ w : V → Finset V → ℝ≥0, AnimalLaws (G := G) Γ w →
      (∑' A : Finset V, (A.card : ℝ≥0∞) * (w o A : ℝ≥0∞)) < ∞ →
      (∑' A : Finset V, (A.card : ℝ≥0∞) ^ 2 * (w o A : ℝ≥0∞)) = ∞ →
      ∀ intensity : ℝ≥0, 0 < intensity →
        0 < zoo w intensity {N | ∃ C : (G.induce (occupied N)).ConnectedComponent,
          C.supp.Infinite}

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_07145.main := by
  intro h1 h2 V G Γ o hinf hconn hlf haut htr hunim hnonam w hlaw hm2 intensity hint
  by_cases hm1 : (∑' A : Finset V, (A.card : ℝ≥0∞) * (w o A : ℝ≥0∞)) = ∞
  · exact h1 G Γ o hinf hconn hlf haut htr hunim hnonam w hlaw hm1 intensity hint
  · exact h2 G Γ o hinf hconn hlf haut htr hunim hnonam w hlaw
      (lt_top_iff_ne_top.mpr hm1) hm2 intensity hint

end OMA.R_arxiv_2505_07145_R1
