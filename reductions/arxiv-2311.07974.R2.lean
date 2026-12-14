import OMAStatements.S_arxiv_2311_07974

namespace OMA.R_arxiv_2311_07974_R2

open OMA.S_arxiv_2311_07974
open scoped ContDiff

def H1 : Prop :=
  ∃ equivariant usual : ℤ, IsGreatest equivariantTB942 equivariant ∧
    IsGreatest ordinaryTB942 usual ∧ equivariant < usual

def H2 : Prop :=
  ∀ K : Curve, IsLegendrian K → IsMirror10125 K → HasTB K (-6) →
    LegendrianIsotopic K (reverseMirror K) ∧
    ¬ ∃ J : Curve, IsStronglyInvertible J ∧ LegendrianIsotopic K J

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2311_07974.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2311_07974_R2
