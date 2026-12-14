import OMAStatements.S_arxiv_1807_06436
import Mathlib

/-!
# Forward and Converse Split of Nordhaus-Gaddum Minimum-Rank Characterization (arxiv-1807.06436)

Splits the biconditional characterizing graphs with `q G + q Gᶜ ≤ n + 2` via four forbidden
isomorphism types into its necessity direction (`→`) and sufficiency direction (`←`).
-/

namespace OMA.R_arxiv_1807_06436_R2

open SimpleGraph OMA.S_arxiv_1807_06436

/-- Necessity (`→`): `q G + q Gᶜ ≤ n + 2` excludes the four exceptional graphs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    q G + q Gᶜ ≤ n + 2 →
      ¬ (Nonempty (G ≃g pathGraph 4) ∨ Nonempty (G ≃g pathGraph 5) ∨
        Nonempty (G ≃g (pathGraph 5)ᶜ) ∨ Nonempty (G ≃g T22))

/-- Sufficiency (`←`): excluding the four exceptional graphs forces `q G + q Gᶜ ≤ n + 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ (Nonempty (G ≃g pathGraph 4) ∨ Nonempty (G ≃g pathGraph 5) ∨
      Nonempty (G ≃g (pathGraph 5)ᶜ) ∨ Nonempty (G ≃g T22)) →
      q G + q Gᶜ ≤ n + 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_06436.main := by
  intro h1 h2 n G
  exact ⟨h1 n G, h2 n G⟩

end OMA.R_arxiv_1807_06436_R2
