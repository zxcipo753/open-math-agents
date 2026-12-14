import OMAStatements.S_arxiv_2301_01137

namespace OMA.R_arxiv_2301_01137_R2

open OMA.S_arxiv_2301_01137
open Classical

def H1 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)),
    (3 : ℕ∞) < F.chromaticNumber →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → bergeExtremal F 3 n = cliqueExtremal F 3 n

def H2 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 4 ≤ k →
    (k : ℕ∞) < F.chromaticNumber →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → bergeExtremal F k n = cliqueExtremal F k n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_01137.main := by
  intro hk3 hk4 m F k hk hchr
  by_cases h3 : k = 3
  · subst h3
    exact hk3 m F hchr
  · exact hk4 m F k (by omega) hchr

end OMA.R_arxiv_2301_01137_R2
