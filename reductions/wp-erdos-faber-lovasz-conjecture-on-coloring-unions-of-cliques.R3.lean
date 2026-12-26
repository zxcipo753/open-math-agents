import OMAStatements.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-!
# Small-Order (`k ≤ 20`) vs. Large-Order (`21 ≤ k`) Split for Erdos-Faber-Lovasz

Splits the Erdos-Faber-Lovasz clique-union colouring conjecture by order `k`:
1. `H1`: Small clique counts `k ≤ 20`.
2. `H2`: Larger clique counts `21 ≤ k`.
-/

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R3

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    k ≤ 20 →
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (unionGraph C).Colorable k

def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    21 ≤ k →
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (unionGraph C).Colorable k

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques.main := by
  intro h1 h2 V _ k C hcard hinter hcov
  by_cases hk : k ≤ 20
  · exact h1 V k C hk hcard hinter hcov
  · exact h2 V k C (by omega) hcard hinter hcov

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R3
