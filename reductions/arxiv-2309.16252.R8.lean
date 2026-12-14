import OMAStatements.S_arxiv_2309_16252
import Mathlib

/-!
# Two-Generator vs Higher-Rank Split of Universal Finitely Generated Perfect Group (arxiv-2309.16252)

Splits existence of a finitely generated perfect group mapping onto every `d`-generated
finite perfect group into the base rank `d = 2` and higher ranks `3 ≤ d`.
-/

namespace OMA.R_arxiv_2309_16252_R8

/-- Base rank `d = 2` (surjecting onto all 2-generated finite perfect groups). -/
def H1 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
      (∃ s : Finset H, s.card ≤ 2 ∧ Subgroup.closure (s : Set H) = ⊤) →
      ∃ f : Γ →* H, Function.Surjective f

/-- Higher ranks `3 ≤ d`. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  intro h1 h2 d hd
  by_cases hd2 : d = 2
  · subst hd2; exact h1
  · exact h2 d (by omega)

end OMA.R_arxiv_2309_16252_R8
