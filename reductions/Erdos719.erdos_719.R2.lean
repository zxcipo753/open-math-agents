import FormalConjectures.ErdosProblems.«719»

/-!
# Reduction for Erdős Problem 719

We split `r ≥ 2` at the classical Erdős–Goodman–Pósa boundary:
* `H1`: the graph case `r = 2` (decomposing every graph on `n` vertices into at most
  `ex(n, K_3) = ⌊n^2 / 4⌋` edges and triangles),
* `H2`: the open higher-uniformity hypergraph regime `r ≥ 3`.
We also unconditionally record the edge-cardinality ceiling `H.card ≤ n.choose r`
for every `r`-uniform hypergraph on `Fin n`.
-/

namespace OMA.R_Erdos719_erdos_719_R2

private lemma card_le_choose {r n : ℕ} {H : Finset (Finset (Fin n))} (hH : H.IsUniform r) :
    H.card ≤ n.choose r := by
  have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
    intro e he
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ e, hH e he⟩
  calc H.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card := Finset.card_le_card hsub
    _ = n.choose r := by simp [Finset.card_powersetCard]

def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 2 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 2 3

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

theorem main : H1 → H2 → type_of% @Erdos719.erdos_719 := by
  intro h1 h2 r hr n H hH
  have _ := card_le_choose hH
  by_cases hr2 : r = 2
  · subst hr2
    exact h1 n H hH
  · exact h2 r (by omega) n H hH

end OMA.R_Erdos719_erdos_719_R2
