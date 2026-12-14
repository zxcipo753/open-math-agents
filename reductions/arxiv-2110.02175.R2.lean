import OMAStatements.S_arxiv_2110_02175

namespace OMA.R_arxiv_2110_02175_R2

open OMA.S_arxiv_2110_02175

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    IsGreatest
      {m : ℕ | ∃ F : Finset (Equiv.Perm (Fin (2 * k))),
        (∀ σ ∈ F, IsPerfectMatching σ) ∧
        (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting 1 σ τ) ∧ F.card = m}
      (Nat.doubleFactorial (2 * 1 - 1) * Nat.doubleFactorial (2 * k - 2 * 1 - 1))

def H2 : Prop :=
  ∀ t k : ℕ, 2 ≤ t → 2 * t ≤ k →
    IsGreatest
      {m : ℕ | ∃ F : Finset (Equiv.Perm (Fin (2 * k))),
        (∀ σ ∈ F, IsPerfectMatching σ) ∧
        (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting t σ τ) ∧ F.card = m}
      (Nat.doubleFactorial (2 * t - 1) * Nat.doubleFactorial (2 * k - 2 * t - 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_02175.main := by
  intro ht1 ht2 t k ht htk
  by_cases h1 : t = 1
  · subst h1
    exact ht1 k (by omega)
  · exact ht2 t k (by omega) htk

end OMA.R_arxiv_2110_02175_R2
