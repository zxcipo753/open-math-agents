import OMAStatements.S_arxiv_2310_19648

namespace OMA.R_arxiv_2310_19648_R2

open OMA.S_arxiv_2310_19648

/-- Ambient isotopy when both J and K are special alternating with J ribbon below K. -/
def H1 : Prop :=
  ∀ J K : Knot, IsSpecialAlternating K → IsSpecialAlternating J →
    RibbonBelow J K → AmbientlyIsotopic J K

/-- Ambient isotopy (or impossibility) when J is not special alternating and ribbon below special alternating K. -/
def H2 : Prop :=
  ∀ J K : Knot, IsSpecialAlternating K → ¬ IsSpecialAlternating J →
    RibbonBelow J K → AmbientlyIsotopic J K

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_19648.main := by
  intro h1 h2 J K hK hR
  by_cases hJ : IsSpecialAlternating J
  · exact h1 J K hK hJ hR
  · exact h2 J K hK hJ hR

end OMA.R_arxiv_2310_19648_R2
