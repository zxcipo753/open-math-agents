import OMAStatements.S_arxiv_2610_22875
import Mathlib

/-!
# Aspect-Ratio Split of Augmented Hole-Count Inequality (arxiv-2610.22875)

Splits `augmented m n ≤ secondOrder m n + limitedHoleCount m n / 3` (`m, n ≥ 2`) into
`m ≤ n` and `n < m`.
-/

namespace OMA.R_arxiv_2610_22875_R2

open OMA.S_arxiv_2610_22875

/-- Case `2 ≤ m ≤ n`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    augmented m n ≤ secondOrder m n + limitedHoleCount m n / 3

/-- Case `2 ≤ n < m`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 ≤ n → n < m →
    augmented m n ≤ secondOrder m n + limitedHoleCount m n / 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_22875.main := by
  intro h1 h2 m n hm hn
  rcases le_or_gt m n with hle | hgt
  · exact h1 m n hm hle
  · exact h2 m n hn hgt

end OMA.R_arxiv_2610_22875_R2
