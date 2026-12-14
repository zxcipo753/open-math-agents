import OMAStatements.S_arxiv_2406_04132

namespace OMA.R_arxiv_2406_04132_R2

open OMA.S_arxiv_2406_04132

/-- Forward direction: periodic rigidity implies virtually Z or torsion-free virtually Z^2. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Infinite G],
    PeriodicallyRigid G → (VirtuallyZ G ∨ (TorsionFree G ∧ VirtuallyZ2 G))

/-- Reverse direction: virtually Z or torsion-free virtually Z^2 implies periodic rigidity. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Infinite G],
    (VirtuallyZ G ∨ (TorsionFree G ∧ VirtuallyZ2 G)) → PeriodicallyRigid G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_04132.main := by
  intro h1 h2 G _ _ _
  exact ⟨h1 G, h2 G⟩

end OMA.R_arxiv_2406_04132_R2
