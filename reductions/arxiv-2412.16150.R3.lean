import OMAStatements.S_arxiv_2412_16150

namespace OMA.R_arxiv_2412_16150_R3

open OMA.S_arxiv_2412_16150

/-- Forward preservation of lamination chains of length k under quasi-isometry of mapping tori. -/
def H1 : Prop :=
  ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s →
  ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
  MappingToriQuasiIsometric φ ψ →
  ∀ k : ℕ, HasLaminationChain φ k → HasLaminationChain ψ k

/-- Reverse preservation of lamination chains of length k under quasi-isometry of mapping tori. -/
def H2 : Prop :=
  ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s →
  ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
  MappingToriQuasiIsometric φ ψ →
  ∀ k : ℕ, HasLaminationChain ψ k → HasLaminationChain φ k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_16150.main := by
  intro h1 h2 r s hr hs φ ψ hqi k
  exact ⟨h1 r s hr hs φ ψ hqi k, h2 r s hr hs φ ψ hqi k⟩

end OMA.R_arxiv_2412_16150_R3
