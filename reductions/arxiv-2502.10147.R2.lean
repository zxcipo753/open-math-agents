import OMAStatements.S_arxiv_2502_10147
import Mathlib

/-!
# General vs Triangle-Free Split of Graph Recoloring Thresholds (arxiv-2502.10147)

Separates the general graph recolorability bound (`cliqueNum + 2 * (maxDegree + 1) ≤ 3 * k`)
from the tighter triangle-free recolorability bound (`8 + 5 * (maxDegree + 1) ≤ 9 * k`).
-/

namespace OMA.R_arxiv_2502_10147_R2

open OMA.S_arxiv_2502_10147

/-- General graph recolorability bound `ω(G) + 2 * (Δ(G) + 1) ≤ 3 * k`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k → IsRecolorable G k

/-- Triangle-free graph recolorability bound `8 + 5 * (Δ(G) + 1) ≤ 9 * k`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.CliqueFree 3 → 8 + 5 * (G.maxDegree + 1) ≤ 9 * k → IsRecolorable G k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_10147.main := by
  intro h1 h2 n G k
  exact ⟨h1 n G k, h2 n G k⟩

end OMA.R_arxiv_2502_10147_R2
