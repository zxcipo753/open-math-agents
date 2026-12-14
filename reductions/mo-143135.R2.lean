import OMAStatements.S_mo_143135

/-!
# Reduce mo-143135 by splitting star-centered Følner sequences into abelian and non-abelian amenable groups

Splits the existence of star-centered Følner sequences in finitely generated amenable groups
into abelian groups (`H1`) and non-abelian groups (`H2`).
-/

namespace OMA.R_mo_143135_R2

open OMA.S_mo_143135

/-- Existence of a star-centered Følner sequence in finitely generated abelian groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∀ a b : G, a * b = b * a) →
    Subgroup.closure (S : Set G) = ⊤ →
    (∃ F : ℕ → Finset G, IsFolnerSeq S F) →
    ∃ F : ℕ → Finset G, IsFolnerSeq S F ∧ ∀ n, ∃ x, IsStarCenter S (F n) x

/-- Existence of a star-centered Følner sequence in finitely generated non-abelian amenable groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∃ a b : G, a * b ≠ b * a) →
    Subgroup.closure (S : Set G) = ⊤ →
    (∃ F : ℕ → Finset G, IsFolnerSeq S F) →
    ∃ F : ℕ → Finset G, IsFolnerSeq S F ∧ ∀ n, ∃ x, IsStarCenter S (F n) x

theorem main : H1 → H2 → type_of% @OMA.S_mo_143135.main := by
  intro h1 h2 G _ S hgen hfol
  by_cases hcomm : ∀ a b : G, a * b = b * a
  · exact h1 G S hcomm hgen hfol
  · push Not at hcomm
    exact h2 G S hcomm hgen hfol

end OMA.R_mo_143135_R2
