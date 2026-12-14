import OMAStatements.S_arxiv_2108_09573

/-!
# Reduction for arXiv:2108.09573

We decouple Conjectures 16 and 17 of Sedlar and Škrekovski into their two independent bounds:
* `H1`: vertex metric dimension bound `dim G ≤ 2 * cyclomatic G - 1` (Conjecture 16),
* `H2`: edge metric dimension bound `edim G ≤ 2 * cyclomatic G - 1` (Conjecture 17).
-/

namespace OMA.R_arxiv_2108_09573_R2

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    IsEmpty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
    (OMA.S_arxiv_2108_09573.dim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    IsEmpty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
    (OMA.S_arxiv_2108_09573.edim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_09573.main := by
  intro h1 h2 V _ G hconn hdeg hncyc
  exact ⟨h1 V G hconn hdeg hncyc, h2 V G hconn hdeg hncyc⟩

end OMA.R_arxiv_2108_09573_R2
