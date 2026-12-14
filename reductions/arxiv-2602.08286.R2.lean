import OMAStatements.S_arxiv_2602_08286

/-!
Reduction R2 for `arxiv-2602.08286`.

Splits Sun's simultaneous primality conjecture for `n > 1` by parity of `n`:
* `H1`: even integers `n > 1`;
* `H2`: odd integers `n > 1`.
-/

namespace OMA.R_arxiv_2602_08286_R2

open OMA.S_arxiv_2602_08286

/-- Simultaneous primality of `x + n*y` and `x² + n*y²` for even `n > 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Even n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
    Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

/-- Simultaneous primality of `x + n*y` and `x² + n*y²` for odd `n > 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
    Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_08286.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hn hev
  · exact h2 n hn hodd

end OMA.R_arxiv_2602_08286_R2
