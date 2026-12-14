import OMAStatements.S_arxiv_2509_20144

namespace OMA.R_arxiv_2509_20144_R2

open OMA.S_arxiv_2509_20144

/-- Upper bound: the p-adic log-norm span has dimension at most |LocalFactor p g| - 1. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ) (hg : g.Monic), Irreducible g →
    Module.finrank ℚ_[p]
      (Submodule.span ℚ_[p] {v : LocalFactor p g → ℚ_[p] |
        ∃ x : AdjoinRoot g, IsPUnit p x ∧ v = logNorm p hg x}) + 1 ≤
      Nat.card (LocalFactor p g)

/-- Lower bound (Gross-Kuz'min regulator nonvanishing): dimension at least |LocalFactor p g| - 1. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : Polynomial ℚ) (hg : g.Monic), Irreducible g →
    Nat.card (LocalFactor p g) ≤
      Module.finrank ℚ_[p]
        (Submodule.span ℚ_[p] {v : LocalFactor p g → ℚ_[p] |
          ∃ x : AdjoinRoot g, IsPUnit p x ∧ v = logNorm p hg x}) + 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_20144.main := by
  intro h1 h2 p _ g hg hirr
  exact le_antisymm (h1 p g hg hirr) (h2 p g hg hirr)

end OMA.R_arxiv_2509_20144_R2
