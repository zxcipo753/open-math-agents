import OMAStatements.S_arxiv_2412_16150

namespace OMA.R_arxiv_2412_16150_R2

open OMA.S_arxiv_2412_16150

def H1 : Prop :=
  ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s →
    ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ →
    ∀ k : ℕ, HasLaminationChain φ k → HasLaminationChain ψ k

def H2 : Prop :=
  ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s →
    ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ →
    ∀ k : ℕ, HasLaminationChain ψ k → HasLaminationChain φ k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_16150.main := by
  intro hmp hmpr r s hr hs φ ψ hqi k
  exact ⟨hmp r s hr hs φ ψ hqi k, hmpr r s hr hs φ ψ hqi k⟩

end OMA.R_arxiv_2412_16150_R2
