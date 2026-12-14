import OMAStatements.S_arxiv_2301_01137

/-!
# Reduction for arXiv:2301.01137

We split the eventual equality `bergeExtremal F k n = cliqueExtremal F k n` (`3 ≤ k`,
`k < F.chromaticNumber`) cleanly at `k = 3`:
* `H1`: `3`-uniform Berge hypergraphs (`k = 3`),
* `H2`: higher uniformities `4 ≤ k`.
-/

namespace OMA.R_arxiv_2301_01137_R2

def H1 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)), ((3 : ℕ) : ℕ∞) < F.chromaticNumber →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      OMA.S_arxiv_2301_01137.bergeExtremal F 3 n = OMA.S_arxiv_2301_01137.cliqueExtremal F 3 n

def H2 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 4 ≤ k → (k : ℕ∞) < F.chromaticNumber →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      OMA.S_arxiv_2301_01137.bergeExtremal F k n = OMA.S_arxiv_2301_01137.cliqueExtremal F k n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_01137.main := by
  intro h1 h2 m F k hk hchr
  by_cases hk3 : k = 3
  · subst hk3
    exact h1 m F hchr
  · exact h2 m F k (by omega) hchr

end OMA.R_arxiv_2301_01137_R2
