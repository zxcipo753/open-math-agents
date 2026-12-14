import OMAStatements.S_arxiv_2408_12441

namespace OMA.R_arxiv_2408_12441_R2

open OMA.S_arxiv_2408_12441

/-- Realization of finite abelian automorphism groups with at most one ramified place. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : Type) [Group G] [Finite G],
    (∀ a b : G, a * b = b * a) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K),
      FiniteDimensional F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G) ∧
        (ramifiedPlaces F K).Subsingleton

/-- Realization of finite non-abelian automorphism groups with at most one ramified place. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : Type) [Group G] [Finite G],
    (¬ ∀ a b : G, a * b = b * a) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K),
      FiniteDimensional F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G) ∧
        (ramifiedPlaces F K).Subsingleton

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_12441.main := by
  intro h1 h2 F _ _ G _ _
  by_cases hab : ∀ a b : G, a * b = b * a
  · exact h1 F G hab
  · exact h2 F G hab

end OMA.R_arxiv_2408_12441_R2
