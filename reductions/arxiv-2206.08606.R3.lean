import OMAStatements.S_arxiv_2206_08606

/-!
# Reduction for arXiv:2206.08606

We decouple the tensor singular-tuple span conjecture into its two independent components:
* `H1`: `SpanStabilizesBeyondBoundary`,
* `H2`: generic membership `T ∈ singularSpan T` for all positive tensor shapes `n`.
-/

namespace OMA.R_arxiv_2206_08606_R3

def H1 : Prop := OMA.S_arxiv_2206_08606.SpanStabilizesBeyondBoundary

def H2 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (n : Fin k → ℕ), (∀ i, 0 < n i) →
    OMA.S_arxiv_2206_08606.HoldsGenerically (fun T : OMA.S_arxiv_2206_08606.Tensor n =>
      T ∈ OMA.S_arxiv_2206_08606.singularSpan T)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_08606.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2206_08606_R3
