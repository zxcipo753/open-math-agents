import OMAStatements.S_arxiv_2102_07249

/-!
# Reduction for arXiv:2102.07249

We split the topological complexity conjecture for real projective spaces `ℝP^n` cleanly
along the Hopf-invariant-one parallelizability boundary:
* `H1`: parallelizable dimensions `n ∈ {1, 3, 7}` (`TC(ℝP^n) = n`),
* `H2`: non-parallelizable dimensions `n ≥ 1, n ∉ {1, 3, 7}` (`TC(ℝP^n) = n + 1`).
-/

namespace OMA.R_arxiv_2102_07249_R1

def H1 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 3 ∨ n = 7) →
    IsLeast {r : ℕ | OMA.S_arxiv_2102_07249.HasPlanner n r} n

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (n = 1 ∨ n = 3 ∨ n = 7) →
    IsLeast {r : ℕ | OMA.S_arxiv_2102_07249.HasPlanner n r} (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2102_07249.main := by
  intro h1 h2 n hn
  by_cases hpar : n = 1 ∨ n = 3 ∨ n = 7
  · simpa [hpar] using h1 n hpar
  · simpa [hpar] using h2 n hn hpar

end OMA.R_arxiv_2102_07249_R1
