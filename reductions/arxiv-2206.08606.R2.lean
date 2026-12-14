import OMAStatements.S_arxiv_2206_08606

/-!
Reduction R1 for `arxiv-2206.08606`.

Decouples the two conjuncts on tensor singular-span stabilization:
* `H1`: `SpanStabilizesBeyondBoundary`;
* `H2`: generic membership `T ∈ singularSpan T` for all positive tensor formats.
-/

namespace OMA.R_arxiv_2206_08606_R2

open OMA.S_arxiv_2206_08606
open scoped BigOperators

/-- Stabilization of the singular span beyond the boundary. -/
def H1 : Prop := SpanStabilizesBeyondBoundary

/-- Generic membership `T ∈ singularSpan T` across all positive tensor formats. -/
def H2 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (n : Fin k → ℕ), (∀ i, 0 < n i) →
    HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_08606.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2206_08606_R2
