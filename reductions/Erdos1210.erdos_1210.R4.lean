import FormalConjectures.ErdosProblems.«1210»

/-!
# Reduction for Erdős Problem 1210

We unconditionally discharge all `n ≤ 2` and eliminate the element `1` from any pairwise-coprime
set `A ⊆ [1, n)` at an additive cost of at most `1` (since `1 / (n - 1) ≤ 1` for `n ≥ 2`).
This reduces the conjecture to sets `A ⊆ [2, n)` with `n ≥ 3`, split by the parity of `n`:
* `H1`: even `n ≥ 4`,
* `H2`: odd `n ≥ 3`.
-/

namespace OMA.R_Erdos1210_erdos_1210_R4

open Finset

private lemma erase_one_shift {n : ℕ} (hn : 2 ≤ n) (A : Finset ℕ) :
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤
      (∑ a ∈ A.erase 1, (1 / ((n : ℝ) - a))) + 1 := by
  by_cases h1 : (1 : ℕ) ∈ A
  · rw [← Finset.add_sum_erase A (fun a => (1 : ℝ) / ((n : ℝ) - a)) h1]
    have hden : (1 : ℝ) ≤ (n : ℝ) - (1 : ℕ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      linarith
    have hfrac : (1 : ℝ) / ((n : ℝ) - (1 : ℕ)) ≤ 1 := by
      exact (div_le_one (by linarith)).mpr hden
    linarith
  · rw [Finset.erase_eq_of_notMem h1]
    linarith

def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → Even n → ∀ A : Finset ℕ,
    (∀ a ∈ A, 2 ≤ a ∧ a < n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (range n).filter Prime, (1 / (p : ℝ))) + C

def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → Odd n → ∀ A : Finset ℕ,
    (∀ a ∈ A, 2 ≤ a ∧ a < n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (range n).filter Prime, (1 / (p : ℝ))) + C

theorem main : H1 → H2 → type_of% @Erdos1210.erdos_1210 := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩
  refine ⟨max 1 (max C1 C2 + 1), fun n A hA hcop => ?_⟩
  have hsum_nonneg : 0 ≤ ∑ p ∈ (range n).filter Prime, (1 / (p : ℝ)) := by
    apply Finset.sum_nonneg
    intro p _
    positivity
  by_cases hn : n < 3
  · interval_cases n
    · have hAempty : A = ∅ := by
        ext a; simp only [Finset.notMem_empty, iff_false]
        intro ha; have := hA a ha; omega
      subst hAempty
      simp only [Finset.sum_empty]
      have : (1 : ℝ) ≤ max 1 (max C1 C2 + 1) := le_max_left _ _
      linarith
    · have hAempty : A = ∅ := by
        ext a; simp only [Finset.notMem_empty, iff_false]
        intro ha; have := hA a ha; omega
      subst hAempty
      simp only [Finset.sum_empty]
      have : (1 : ℝ) ≤ max 1 (max C1 C2 + 1) := le_max_left _ _
      linarith
    · have hsub : A ⊆ {1} := by
        intro a ha
        simp only [Finset.mem_singleton]
        have := hA a ha
        omega
      have hle : ∑ a ∈ A, (1 / ((2 : ℝ) - a)) ≤ 1 := by
        by_cases h1A : 1 ∈ A
        · have hAeq : A = {1} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h1A)
          subst hAeq
          norm_num
        · have hAempty : A = ∅ := by
            ext a; simp only [Finset.notMem_empty, iff_false]
            intro ha; have := Finset.mem_singleton.mp (hsub ha); exact h1A (this ▸ ha)
          subst hAempty
          norm_num
      have : (1 : ℝ) ≤ max 1 (max C1 C2 + 1) := le_max_left _ _
      linarith
  · have hn3 : 3 ≤ n := by omega
    have hshift := erase_one_shift (by omega : 2 ≤ n) A
    have hA' : ∀ a ∈ A.erase 1, 2 ≤ a ∧ a < n := by
      intro a ha
      obtain ⟨hne, haA⟩ := Finset.mem_erase.mp ha
      obtain ⟨hge1, hlt⟩ := hA a haA
      omega
    have hcop' : ∀ a ∈ A.erase 1, ∀ b ∈ A.erase 1, a ≠ b → a.Coprime b := by
      intro a ha b hb hab
      exact hcop a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
    have hC1 : C1 + 1 ≤ max 1 (max C1 C2 + 1) :=
      le_trans (by linarith [le_max_left C1 C2]) (le_max_right _ _)
    have hC2 : C2 + 1 ≤ max 1 (max C1 C2 + 1) :=
      le_trans (by linarith [le_max_right C1 C2]) (le_max_right _ _)
    rcases Nat.even_or_odd n with hev | hodd
    · have hb := h1 n hn3 hev (A.erase 1) hA' hcop'
      linarith
    · have hb := h2 n hn3 hodd (A.erase 1) hA' hcop'
      linarith

end OMA.R_Erdos1210_erdos_1210_R4
