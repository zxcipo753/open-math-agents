import OMAStatements.S_arxiv_2406_04132

namespace OMA.R_arxiv_2406_04132_R1

open OMA.S_arxiv_2406_04132

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Infinite G],
    PeriodicallyRigid G → (VirtuallyZ G ∨ (TorsionFree G ∧ VirtuallyZ2 G))

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Infinite G],
    (VirtuallyZ G ∨ (TorsionFree G ∧ VirtuallyZ2 G)) → PeriodicallyRigid G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_04132.main := by
  intro hmp hmpr G _ _ _
  exact ⟨hmp G, hmpr G⟩

end OMA.R_arxiv_2406_04132_R1
