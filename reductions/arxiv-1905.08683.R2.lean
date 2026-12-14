import OMAStatements.S_arxiv_1905_08683
import Mathlib

/-!
# Bipartite vs Non-Bipartite Split of Graham's Pebbling Conjecture (arxiv-1905.08683)

Splits Graham's Cartesian-product pebbling conjecture `pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H`
into pairs where both factors `G, H` are bipartite and pairs where at least one factor is non-bipartite.
-/

namespace OMA.R_arxiv_1905_08683_R2

open OMA.S_arxiv_1905_08683

/-- Both connected factor graphs `G` and `H` are bipartite. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected → G.IsBipartite → H.IsBipartite →
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

/-- At least one of the connected factor graphs `G, H` is non-bipartite. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected → ¬ (G.IsBipartite ∧ H.IsBipartite) →
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_08683.main := by
  intro h1 h2 V W _ _ G H hG hH
  by_cases hbip : G.IsBipartite ∧ H.IsBipartite
  · exact h1 V W G H hG hH hbip.1 hbip.2
  · exact h2 V W G H hG hH hbip

end OMA.R_arxiv_1905_08683_R2
