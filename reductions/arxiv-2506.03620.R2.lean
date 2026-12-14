import OMAStatements.S_arxiv_2506_03620

namespace OMA.R_arxiv_2506_03620_R2

open OMA.S_arxiv_2506_03620

/-- Lower bound (13/66) * pi(s(a, b)) <= pi(a, b) for coprime b > a >= 3. -/
def H1 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    (13 / 66 : ℝ) * (Nat.primeCounting (a * b - a - b) : ℝ) ≤ (piAB a b : ℝ)

/-- Upper bound pi(a, b) <= (1/2) * pi(s(a, b)) for coprime b > a >= 3. -/
def H2 : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    (piAB a b : ℝ) ≤ (1 / 2 : ℝ) * (Nat.primeCounting (a * b - a - b) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_03620.main := by
  intro h1 h2 a b ha hab hcop
  exact ⟨h1 a b ha hab hcop, h2 a b ha hab hcop⟩

end OMA.R_arxiv_2506_03620_R2
