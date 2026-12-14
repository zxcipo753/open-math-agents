import OMAStatements.S_arxiv_2101_03537


/-!
Reduction R2 for `arxiv-2101.03537`.
-/

namespace OMA.R_arxiv_2101_03537_R2

open OMA.S_arxiv_2101_03537

def H1 : Prop :=
  ∀ (a b : ℕ) (H : Bigraph a b), a ≤ b → (underlyingGraph H).IsAcyclic →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

def H2 : Prop :=
  ∀ (a b : ℕ) (H : Bigraph a b), b < a → (underlyingGraph H).IsAcyclic →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_03537.main := by
  intro hle hgt a b H hacyc
  by_cases h : a ≤ b
  · exact hle a b H h hacyc
  · exact hgt a b H (by omega) hacyc

end OMA.R_arxiv_2101_03537_R2
