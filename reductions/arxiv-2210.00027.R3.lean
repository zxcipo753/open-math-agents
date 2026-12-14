import OMAStatements.S_arxiv_2210_00027

/-!
# Reduction for arXiv:2210.00027 (Riesz–Titchmarsh Discrete Hilbert Norm)

We decouple `IsLeast (boundConstants p) (hilbertNorm p)` into its two exact halves:
* `H1`: upper bound (`hilbertNorm p ∈ boundConstants p`),
* `H2`: sharpness lower bound (`∀ C ∈ boundConstants p, hilbertNorm p ≤ C`).
-/

namespace OMA.R_arxiv_2210_00027_R3

def H1 : Prop :=
  ∀ p : ℝ, 1 < p → OMA.S_arxiv_2210_00027.hilbertNorm p ∈ OMA.S_arxiv_2210_00027.boundConstants p

def H2 : Prop :=
  ∀ p : ℝ, 1 < p → ∀ C ∈ OMA.S_arxiv_2210_00027.boundConstants p,
    OMA.S_arxiv_2210_00027.hilbertNorm p ≤ C

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_00027.main := by
  intro h1 h2 p hp
  exact ⟨h1 p hp, fun C hC => h2 p hp C hC⟩

end OMA.R_arxiv_2210_00027_R3
