import OMAStatements.S_arxiv_2609_13666
import Mathlib

/-!
# Upper-Bound, Rigidity, and Isomorphism-Invariance Decomposition (arxiv-2609.13666)

Separates the spectral extremal theorem for wheel-free graphs into three parts:
the spectral-radius upper bound (`H1`), extremal rigidity (`H2`), and spectral-radius
invariance under graph isomorphism (`H3`), unifying thresholds via `max m₁ m₂`.
-/

namespace OMA.R_arxiv_2609_13666_R2

open OMA.S_arxiv_2609_13666

/-- Spectral radius upper bound for sufficiently large wheel-free connected graphs. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m₁ : ℕ,
    ∀ (q r : ℕ), 1 ≤ r → r < k →
    let m := k.choose 2 + k * q + r
    m₁ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → G.edgeSet.ncard = m → IsWheelFree k G →
      spectralRadius G ≤ spectralRadius (ExtremalGraph k q r)

/-- Rigidity: equality in the spectral-radius bound forces isomorphism to `ExtremalGraph k q r`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m₂ : ℕ,
    ∀ (q r : ℕ), 1 ≤ r → r < k →
    let m := k.choose 2 + k * q + r
    m₂ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → G.edgeSet.ncard = m → IsWheelFree k G →
      spectralRadius G = spectralRadius (ExtremalGraph k q r) →
      Nonempty (G ≃g ExtremalGraph k q r)

/-- Isomorphism invariance of `spectralRadius` against `ExtremalGraph k q r`. -/
def H3 : Prop :=
  ∀ (k q r n : ℕ) (G : SimpleGraph (Fin n)),
    Nonempty (G ≃g ExtremalGraph k q r) →
    spectralRadius G = spectralRadius (ExtremalGraph k q r)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_13666.main := by
  intro h1 h2 h3 k hk
  rcases h1 k hk with ⟨m₁, hm1⟩
  rcases h2 k hk with ⟨m₂, hm2⟩
  refine ⟨max m₁ m₂, ?_⟩
  intro q r hr1 hrk m hm n G hconn hedge hwf
  refine ⟨hm1 q r hr1 hrk (le_trans (le_max_left _ _) hm) n G hconn hedge hwf,
    ⟨hm2 q r hr1 hrk (le_trans (le_max_right _ _) hm) n G hconn hedge hwf,
     h3 k q r n G⟩⟩

end OMA.R_arxiv_2609_13666_R2
