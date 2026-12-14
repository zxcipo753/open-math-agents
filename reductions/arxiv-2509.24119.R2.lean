import OMAStatements.S_arxiv_2509_24119

namespace OMA.R_arxiv_2509_24119_R2

open UpperHalfPlane CongruenceSubgroup OMA.S_arxiv_2509_24119

/-- Finiteness of degree-d newform rationality fields for weights k <= 1. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℤ, k ≤ 1 →
    {K : IntermediateField ℚ ℂ | Module.finrank ℚ K = d ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) k,
        IsNewform N k f ∧ K = rationalityField f}.Finite

/-- Finiteness of degree-d newform rationality fields for classical weights k >= 2. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℤ, 2 ≤ k →
    {K : IntermediateField ℚ ℂ | Module.finrank ℚ K = d ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) k,
        IsNewform N k f ∧ K = rationalityField f}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_24119.main := by
  intro h1 h2 d hd k
  by_cases hk : k ≤ 1
  · exact h1 d hd k hk
  · exact h2 d hd k (by omega)

end OMA.R_arxiv_2509_24119_R2
