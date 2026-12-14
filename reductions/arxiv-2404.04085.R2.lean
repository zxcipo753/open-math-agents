import OMAStatements.S_arxiv_2404_04085

namespace OMA.R_arxiv_2404_04085_R2

open OMA.S_arxiv_2404_04085

def H1 : Prop :=
  HasMagneticDepth 1 candidateFour

def H2 : Prop :=
  HasMagneticDepth 2 candidateSixA

def H3 : Prop :=
  HasMagneticDepth 2 candidateSixB

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2404_04085.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2404_04085_R2
