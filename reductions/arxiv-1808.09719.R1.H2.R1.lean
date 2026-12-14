import OMAReductions.R_arxiv_1808_09719_R1

/-! A digit-frequency criterion for transcendence of a converted limit. -/

namespace OMA.R_arxiv_1808_09719_R1_H2_R1

open Filter OMA.S_arxiv_1808_09719

/-- Unbounded averages of the normalized input digits. -/
def H1 : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → 2 < (minpoly ℚ x).natDegree →
    let z := if |x| < 1 then |x|⁻¹ else |x|
    ∀ C : ℕ, ∃ n : ℕ, C * (n+1) < ∑ i ∈ Finset.range (n+1), partialQuotient z i

/-- Transfer of sealed digits to the absolute value of the limit, allowing
a bounded discrepancy at the ends and excluding an eventual tail of ones. -/
def H2 : Prop :=
  ∀ x y : ℝ, IsAlgebraic ℚ x → 2 < (minpoly ℚ x).natDegree →
    Tendsto (jimmApproximation x) atTop (nhds y) →
    let z := if |x| < 1 then |x|⁻¹ else |x|
    let D := fun m => ((Finset.range m).filter fun i => partialQuotient |y| i ≠ 1).card
    (∀ B : ℕ, ∃ m, B < D m) ∧ ∀ n : ℕ,
      D (convertedPrefix z n).1.length ≤
        ((convertedPrefix z n).1.filter fun d => d != 1).length + 2

/-- For algebraic numbers, infinitely many deviations from one have positive
lower density. The additive unit absorbs an initial string of ones. -/
def H3 : Prop :=
  ∀ y : ℝ, IsAlgebraic ℚ y →
    let D := fun m => ((Finset.range m).filter fun i => partialQuotient |y| i ≠ 1).card
    (∀ B : ℕ, ∃ m, B < D m) → ∃ C : ℕ, ∀ m, m ≤ C * (D m + 1)

lemma prefix_bounds (z : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), partialQuotient z i) ≤
      (convertedPrefix z n).1.length + 2*(n+1) ∧
    ((convertedPrefix z n).1.filter fun d => d != 1).length ≤ n := by
  induction n with
  | zero =>
    simp [convertedPrefix]
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : partialQuotient z (n+1) = 1
    · simp only [convertedPrefix, h, if_true]
      omega
    · simp [convertedPrefix, h, List.filter_append]
      rw [List.filter_cons]
      split <;> simp <;> omega

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1808_09719_R1.H2 := by
  intro growth transfer density x y hx hd lim hy
  let z := if |x| < 1 then |x|⁻¹ else |x|
  obtain ⟨many,upper⟩ := transfer x y hx hd lim
  obtain ⟨C,lower⟩ := density y hy many
  obtain ⟨n,large⟩ := growth x hx hd (3*C+2)
  obtain ⟨size,sparse⟩ := prefix_bounds z n
  have short : (convertedPrefix z n).1.length ≤ C * (n + 3) :=
    (lower _).trans (Nat.mul_le_mul_left C
      (Nat.succ_le_succ ((upper n).trans (Nat.add_le_add_right sparse 2))))
  have small := size.trans (Nat.add_le_add_right short (2*(n+1)))
  exact large.not_ge (small.trans (by nlinarith))

end OMA.R_arxiv_1808_09719_R1_H2_R1
