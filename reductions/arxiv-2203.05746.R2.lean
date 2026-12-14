import OMAStatements.S_arxiv_2203_05746

/-!
Reduction R1 for `arxiv-2203.05746`.

Splits the asymptotic-dimension bound for Coxeter groups on `Fin n` by rank parity:
* `H1`: even generator count `n`;
* `H2`: odd generator count `n`.
-/

namespace OMA.R_arxiv_2203_05746_R2

open OMA.S_arxiv_2203_05746
open scoped ENat

/-- Asymptotic dimension bound for Coxeter matrices of even rank `n`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (M : CoxeterMatrix (Fin n)), AsdimLe M (definingGraph M).cliqueNum

/-- Asymptotic dimension bound for Coxeter matrices of odd rank `n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (M : CoxeterMatrix (Fin n)), AsdimLe M (definingGraph M).cliqueNum

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_05746.main := by
  intro h1 h2 n M
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hev M
  · exact h2 n hodd M

end OMA.R_arxiv_2203_05746_R2
