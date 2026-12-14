import OMAStatements.S_arxiv_2106_14953

/-!
# Reduction for arXiv:2106.14953

We split the density-1 equivalence of `k`-powerfreeness between `n` and its aliquot sum `s(n)`
cleanly at `k = 2`:
* `H1`: the squarefree case `k = 2`,
* `H2`: higher powers `3 ≤ k`.
-/

namespace OMA.R_arxiv_2106_14953_R2

def H1 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (({n : ℕ | n < N ∧ (OMA.S_arxiv_2106_14953.Powerfree 2 n ↔
      OMA.S_arxiv_2106_14953.Powerfree 2 (OMA.S_arxiv_2106_14953.s n))}).ncard : ℝ) / N)
    Filter.atTop (nhds 1)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Filter.Tendsto
      (fun N : ℕ => (({n : ℕ | n < N ∧ (OMA.S_arxiv_2106_14953.Powerfree k n ↔
        OMA.S_arxiv_2106_14953.Powerfree k (OMA.S_arxiv_2106_14953.s n))}).ncard : ℝ) / N)
      Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_14953.main := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst hk2
    exact h1
  · exact h2 k (by omega)

end OMA.R_arxiv_2106_14953_R2
