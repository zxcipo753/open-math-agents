import OMAReductions.R_Erdos264_erdos_264_parts_ii_R1

/-!
# Starting-Index Lower Bound (`2 ≤ N0`) and Perturbation-Sign Dichotomy (One-Signed vs. Sign-Changing) for `Erdos264.erdos_264.parts.ii.R1.H2`

Unconditionally proves that `1 ≤ B < N0.factorial` forces `2 ≤ N0` (since `0! = 1! = 1`), and
splits the bounded nonzero integer perturbations `b : ℕ → ℤ` (`0 < |b n| ≤ B`) cleanly into:
- `H1`: constant-sign perturbations (`(∀ n, 0 < b n) ∨ (∀ n, b n < 0)`);
- `H2`: sign-changing perturbations (`(∃ n, 0 < b n) ∧ (∃ n, b n < 0)`).
-/

namespace OMA.R_Erdos264_erdos_264_parts_ii_R1_H2_R2

/-- Constant-sign bounded perturbations `(∀ n, 0 < b n) ∨ (∀ n, b n < 0)` with `2 ≤ N0`. -/
def H1 : Prop :=
  ∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 ≤ B → 2 ≤ N0 → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    ((∀ n : ℕ, 0 < b n) ∨ (∀ n : ℕ, b n < 0)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

/-- Sign-changing bounded perturbations `(∃ n, 0 < b n) ∧ (∃ n, b n < 0)` with `2 ≤ N0`. -/
def H2 : Prop :=
  ∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 ≤ B → 2 ≤ N0 → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    ((∃ n : ℕ, 0 < b n) ∧ (∃ n : ℕ, b n < 0)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos264_erdos_264_parts_ii_R1.H2 := by
  intro hone hmix B N0 b hB hBN hb
  have hN0 : 2 ≤ N0 := by
    by_contra hlt
    have hcases : N0 = 0 ∨ N0 = 1 := by omega
    rcases hcases with rfl | rfl <;> simp at hBN <;> omega
  by_cases hpos : ∀ n : ℕ, 0 < b n
  · exact hone B N0 b hB hN0 hBN hb (Or.inl hpos)
  · by_cases hneg : ∀ n : ℕ, b n < 0
    · exact hone B N0 b hB hN0 hBN hb (Or.inr hneg)
    · push Not at hpos hneg
      obtain ⟨n₁, hn₁⟩ := hpos
      obtain ⟨n₂, hn₂⟩ := hneg
      have hlt1 : b n₁ < 0 := lt_of_le_of_ne hn₁ (hb n₁).1
      have hgt2 : 0 < b n₂ := lt_of_le_of_ne hn₂ (hb n₂).1.symm
      exact hmix B N0 b hB hN0 hBN hb ⟨⟨n₂, hgt2⟩, ⟨n₁, hlt1⟩⟩

end OMA.R_Erdos264_erdos_264_parts_ii_R1_H2_R2
