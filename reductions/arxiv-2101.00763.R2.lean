import OMAStatements.S_arxiv_2101_00763

/-!
# Reduction for arXiv:2101.00763

We decouple the conjecture into its two independent harmonic-analysis statements:
* `H1`: `BidiscNehari`,
* `H2`: `DyadicCharacterization`.
-/

namespace OMA.R_arxiv_2101_00763_R2

def H1 : Prop := OMA.S_arxiv_2101_00763.BidiscNehari

def H2 : Prop := OMA.S_arxiv_2101_00763.DyadicCharacterization

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_00763.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2101_00763_R2
