import OMAStatements.S_arxiv_2502_05875

namespace OMA.R_arxiv_2502_05875_R2

open OMA.S_arxiv_2502_05875

/-- Profinite semidistributivity of extended weak order for finite-rank Coxeter matrices. -/
def H1 : Prop :=
  ∀ (I : Type) [Finite I] (M : CoxeterMatrix I),
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L

/-- Profinite semidistributivity of extended weak order for infinite-rank Coxeter matrices. -/
def H2 : Prop :=
  ∀ (I : Type) [Infinite I] (M : CoxeterMatrix I),
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_05875.main := by
  intro h1 h2 I M
  rcases finite_or_infinite I with _ | _
  · exact h1 I M
  · exact h2 I M

end OMA.R_arxiv_2502_05875_R2
