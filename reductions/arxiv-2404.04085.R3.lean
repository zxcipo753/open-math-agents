import OMAStatements.S_arxiv_2404_04085

namespace OMA.R_arxiv_2404_04085_R3

open OMA.S_arxiv_2404_04085

/-- The weight-4 candidate has magnetic depth 1. -/
def H1 : Prop := HasMagneticDepth 1 candidateFour

/-- The first weight-6 candidate has magnetic depth 2. -/
def H2 : Prop := HasMagneticDepth 2 candidateSixA

/-- The second weight-6 candidate has magnetic depth 2. -/
def H3 : Prop := HasMagneticDepth 2 candidateSixB

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2404_04085.main := fun h1 h2 h3 =>
  ⟨h1, h2, h3⟩

end OMA.R_arxiv_2404_04085_R3
