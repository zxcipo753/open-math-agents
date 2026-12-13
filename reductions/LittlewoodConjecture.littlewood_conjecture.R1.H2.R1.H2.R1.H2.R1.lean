import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Fractional-Part Normalization, Unified Bad-Approximability Threshold, and Q-Linear Independence Split for Littlewood's Conjecture

Refines `LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R1.H2` by proving unconditionally:
1. Periodicity of `distToNearestInt` modulo integers: `distToNearestInt (x - (k : ℤ)) = distToNearestInt x`,
   so replacing `(α, β)` by their fractional parts `(Int.fract α, Int.fract β)` preserves
   `Irrational`, `distToNearestInt (n * ·)`, and every Diophantine inequality, reducing to `α, β ∈ (0, 1)`.
2. Merging the two bad-approximability witnesses `(m₁, N₁)` and `(m₂, N₂)` into a single pair
   `(m, N₀) = (max m₁ m₂, max N₁ N₂)` valid for both `α` and `β`.
3. Splitting on whether `{1, α, β}` is `ℚ`-linearly dependent (`H1`, the classically known case)
   or `ℚ`-linearly independent (`H2`, the open core).
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1

private lemma distToNearestInt_sub_int (x : ℝ) (k : ℤ) :
    distToNearestInt (x - (k : ℝ)) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_sub_intCast]
  push_cast
  ring_nf

private lemma distToNearestInt_nat_mul_fract (n : ℕ) (x : ℝ) :
    distToNearestInt ((n : ℝ) * Int.fract x) = distToNearestInt ((n : ℝ) * x) := by
  have heq : (n : ℝ) * Int.fract x = (n : ℝ) * x - (((n : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [heq, distToNearestInt_sub_int]

private lemma fract_pos_of_irrational {x : ℝ} (hx : Irrational x) : 0 < Int.fract x := by
  have hnn : 0 ≤ Int.fract x := Int.fract_nonneg x
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have heq : x = (⌊x⌋ : ℝ) := by
      have hsub : x - (⌊x⌋ : ℝ) = 0 := by
        rw [← Int.fract]
        exact h0.symm
      linarith
    exact hx ⟨(⌊x⌋ : ℚ), by push_cast; exact heq.symm⟩
  · exact hpos

private lemma irrational_fract {x : ℝ} (hx : Irrational x) : Irrational (Int.fract x) := by
  intro ⟨r, hr⟩
  rw [Int.fract] at hr
  refine hx ⟨r + (⌊x⌋ : ℚ), ?_⟩
  push_cast
  linarith

/-- `ℚ`-linearly dependent case (`∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a * α + b * β = c`) on `(0, 1)^2`. -/
def H1 : Prop :=
  ∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → Irrational α → Irrational β →
    (∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * α + (b : ℝ) * β = (c : ℝ)) →
    (∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α)) ∧
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * β))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α) * distToNearestInt ((n : ℝ) * β)) < 1

/-- `ℚ`-linearly independent case (`1, α, β` linearly independent over `ℚ`) on `(0, 1)^2` with
unified bad-approximability threshold `(m, N₀)`. -/
def H2 : Prop :=
  ∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → Irrational α → Irrational β →
    (∀ a b c : ℤ, (a : ℝ) * α + (b : ℝ) * β = (c : ℝ) → a = 0 ∧ b = 0 ∧ c = 0) →
    (∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α)) ∧
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * β))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α) * distToNearestInt ((n : ℝ) * β)) < 1

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 α β hα hβ ⟨m₁, N₁, hm₁, hba₁⟩ ⟨m₂, N₂, hm₂, hba₂⟩ k N hk
  set α' := Int.fract α
  set β' := Int.fract β
  have hα'0 : 0 < α' := fract_pos_of_irrational hα
  have hα'1 : α' < 1 := Int.fract_lt_one α
  have hβ'0 : 0 < β' := fract_pos_of_irrational hβ
  have hβ'1 : β' < 1 := Int.fract_lt_one β
  have hα'irr : Irrational α' := irrational_fract hα
  have hβ'irr : Irrational β' := irrational_fract hβ
  have hunif : ∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α')) ∧
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * β')) := by
    refine ⟨max m₁ m₂, max N₁ N₂, le_trans hm₁ (le_max_left m₁ m₂), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
    have h1n := hba₁ n hn1
    have h2n := hba₂ n hn2
    have hm1le : (m₁ : ℝ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast le_max_left m₁ m₂
    have hm2le : (m₂ : ℝ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast le_max_right m₁ m₂
    have hdα : 0 ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * α) :=
      mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _)
    have hdβ : 0 ≤ (n : ℝ) * distToNearestInt ((n : ℝ) * β) :=
      mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _)
    constructor
    · rw [distToNearestInt_nat_mul_fract]
      exact le_trans h1n (mul_le_mul_of_nonneg_right hm1le hdα)
    · rw [distToNearestInt_nat_mul_fract]
      exact le_trans h2n (mul_le_mul_of_nonneg_right hm2le hdβ)
  have hres : ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α') * distToNearestInt ((n : ℝ) * β')) < 1 := by
    by_cases hdep : ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * α' + (b : ℝ) * β' = (c : ℝ)
    · exact h1 α' β' hα'0 hα'1 hβ'0 hβ'1 hα'irr hβ'irr hdep hunif k N hk
    · push Not at hdep
      have hind : ∀ a b c : ℤ, (a : ℝ) * α' + (b : ℝ) * β' = (c : ℝ) → a = 0 ∧ b = 0 ∧ c = 0 := by
        intro a b c habc
        have ha : a = 0 := by
          by_contra hne
          exact hdep a b c (Or.inl hne) habc
        have hb : b = 0 := by
          by_contra hne
          exact hdep a b c (Or.inr hne) habc
        subst ha hb
        simp only [Int.cast_zero, zero_mul, add_zero] at habc
        have hc : c = 0 := by exact_mod_cast habc.symm
        exact ⟨rfl, rfl, hc⟩
      exact h2 α' β' hα'0 hα'1 hβ'0 hβ'1 hα'irr hβ'irr hind hunif k N hk
  obtain ⟨n, hNn, hlt⟩ := hres
  refine ⟨n, hNn, ?_⟩
  dsimp only [α', β'] at hlt
  rw [distToNearestInt_nat_mul_fract, distToNearestInt_nat_mul_fract] at hlt
  exact hlt

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1
