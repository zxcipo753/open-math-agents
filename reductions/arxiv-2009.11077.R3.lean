import OMAStatements.S_arxiv_2009_11077

/-!
# Reduction for arXiv:2009.11077

We decouple the homotopy-type characterization of graphs without induced `3k`-cycles into:
* `H1`: forward implication (all induced independence complexes contractible or spheres implies no forbidden `3k`-cycle),
* `H2`: reverse implication (no forbidden `3k`-cycle implies every induced independence complex is contractible or homotopy-equivalent to a sphere).
-/

namespace OMA.R_arxiv_2009_11077_R3

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ U : Set (Fin n), ContractibleSpace (OMA.S_arxiv_2009_11077.IndependenceRealization G U) ∨
      ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv
        (OMA.S_arxiv_2009_11077.IndependenceRealization G U) (OMA.S_arxiv_2009_11077.SphereIn d))) →
    ¬ OMA.S_arxiv_2009_11077.HasForbiddenCycle G

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ OMA.S_arxiv_2009_11077.HasForbiddenCycle G →
    ∀ U : Set (Fin n), ContractibleSpace (OMA.S_arxiv_2009_11077.IndependenceRealization G U) ∨
      ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv
        (OMA.S_arxiv_2009_11077.IndependenceRealization G U) (OMA.S_arxiv_2009_11077.SphereIn d))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_11077.main := by
  intro h1 h2 n G
  exact ⟨h1 n G, h2 n G⟩

end OMA.R_arxiv_2009_11077_R3
