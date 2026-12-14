import OMAStatements.S_arxiv_2403_10727
import Mathlib

/-!
# Noetherian vs Non-Noetherian Ring Split of Gorenstein Projective Precovers (arxiv-2403.10727)

Splits existence of Gorenstein projective precovers for all `R`-modules into Noetherian
rings (`IsNoetherianRing R`) and non-Noetherian rings (`¬ IsNoetherianRing R`).
-/

namespace OMA.R_arxiv_2403_10727_R2

open OMA.S_arxiv_2403_10727

/-- Gorenstein projective precovers over Noetherian rings. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R], IsNoetherianRing R →
    ∀ (M : Type) [AddCommGroup M] [Module R M], HasGorensteinProjectivePrecover R M

/-- Gorenstein projective precovers over non-Noetherian rings. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R], ¬ IsNoetherianRing R →
    ∀ (M : Type) [AddCommGroup M] [Module R M], HasGorensteinProjectivePrecover R M

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_10727.main := by
  intro h1 h2 R _ M _ _
  by_cases hnoeth : IsNoetherianRing R
  · exact h1 R hnoeth M
  · exact h2 R hnoeth M

end OMA.R_arxiv_2403_10727_R2
