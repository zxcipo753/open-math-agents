import OMAStatements.S_arxiv_2011_07244

/-!
# Reduction for arXiv:2011.07244

We decouple the Reuleaux triangle extremality conjecture for unit-width planar bodies into:
* `H1`: maximality of the first `p`-Laplacian Dirichlet eigenvalue (`p ≥ 1`),
* `H2`: minimality of the inradius `(inradius K)⁻¹ ≤ (inradius (reuleaux v))⁻¹`.
-/

namespace OMA.R_arxiv_2011_07244_R2

def H1 : Prop :=
  ∀ v : Fin 3 → OMA.S_arxiv_2011_07244.Plane, (∀ i j, i ≠ j → dist (v i) (v j) = 1) →
    ∀ K : Set OMA.S_arxiv_2011_07244.Plane, OMA.S_arxiv_2011_07244.IsUnitWidthBody K →
      ∀ p : ℝ, 1 ≤ p →
        OMA.S_arxiv_2011_07244.firstEigenvalue K p ≤
          OMA.S_arxiv_2011_07244.firstEigenvalue (OMA.S_arxiv_2011_07244.reuleaux v) p

def H2 : Prop :=
  ∀ v : Fin 3 → OMA.S_arxiv_2011_07244.Plane, (∀ i j, i ≠ j → dist (v i) (v j) = 1) →
    ∀ K : Set OMA.S_arxiv_2011_07244.Plane, OMA.S_arxiv_2011_07244.IsUnitWidthBody K →
      (OMA.S_arxiv_2011_07244.inradius K)⁻¹ ≤
        (OMA.S_arxiv_2011_07244.inradius (OMA.S_arxiv_2011_07244.reuleaux v))⁻¹

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2011_07244.main := by
  intro h1 h2 v hv K hK
  exact ⟨h1 v hv K hK, h2 v hv K hK⟩

end OMA.R_arxiv_2011_07244_R2
