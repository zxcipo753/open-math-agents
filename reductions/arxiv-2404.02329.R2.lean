import OMAStatements.S_arxiv_2404_02329

namespace OMA.R_arxiv_2404_02329_R2

open OMA.S_arxiv_2404_02329

/-- Fiori's Linnik upper bound for even moduli n > 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → Even n → ∀ a : ℕ, a < n → Nat.Coprime a n →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
      (p : ℝ) < 3 * (n.totient : ℝ) * Real.log n * Real.log (n.totient : ℝ)

/-- Fiori's Linnik upper bound for odd moduli n > 3. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → Odd n → ∀ a : ℕ, a < n → Nat.Coprime a n →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
      (p : ℝ) < 3 * (n.totient : ℝ) * Real.log n * Real.log (n.totient : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_02329.main := by
  intro h1 h2 n hn a ha hcop
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he a ha hcop
  · exact h2 n hn ho a ha hcop

end OMA.R_arxiv_2404_02329_R2
