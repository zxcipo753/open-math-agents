import OMAStatements.S_arxiv_2001_08705

/-!
Reduction R1 for `arxiv-2001.08705`.

Since `p ≠ 1 / 2` follows from `∀ r ≥ 2, p ≠ 1 / r`, splits the edge-probability interval `(0, 1)`
at `1 / 2`:
* `H1`: sparse regime `0 < p < 1 / 2`;
* `H2`: dense regime `1 / 2 < p < 1`.
-/

namespace OMA.R_arxiv_2001_08705_R1

open Filter Topology OMA.S_arxiv_2001_08705
open scoped BigOperators

/-- Asymptotic winning advantage for Alice in the sparse regime `0 < p < 1 / 2`. -/
def H1 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 → (∀ r : ℕ, 2 ≤ r → p ≠ 1 / (r : ℝ)) →
    ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun m : ℕ =>
        let n := 2 * (m + 1)
        probability n p fun G =>
          ∃ k : ℕ, (k : ℝ) ≤ (1 - ε) * (p * n / 2) ∧ AliceWins G k)
        atTop (𝓝 1)

/-- Asymptotic winning advantage for Alice in the dense regime `1 / 2 < p < 1`. -/
def H2 : Prop :=
  ∀ p : ℝ, 1 / 2 < p → p < 1 →
    ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun m : ℕ =>
        let n := 2 * (m + 1)
        probability n p fun G =>
          ∃ k : ℕ, (k : ℝ) ≤ (1 - ε) * (p * n / 2) ∧ AliceWins G k)
        atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_08705.main := by
  intro h1 h2 p hp0 hp1 hne
  have hne2 : p ≠ 1 / 2 := by simpa using hne 2 le_rfl
  rcases lt_or_gt_of_ne hne2 with hlt | hgt
  · exact h1 p hp0 hlt hne
  · exact h2 p hgt hp1

end OMA.R_arxiv_2001_08705_R1
