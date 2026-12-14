import OMAStatements.S_arxiv_2005_05505

/-!
Reduction R1 for `arxiv-2005.05505`.

Splits 4-avoidability of avoidable palindromes by palindrome length parity:
* `H1`: even-length avoidable palindromes;
* `H2`: odd-length avoidable palindromes.
-/

namespace OMA.R_arxiv_2005_05505_R1

open OMA.S_arxiv_2005_05505

/-- Every even-length avoidable palindrome is 4-avoidable. -/
def H1 : Prop := ∀ p : List ℕ, Even p.length → p.reverse = p → Avoidable p → KAvoidable 4 p

/-- Every odd-length avoidable palindrome is 4-avoidable. -/
def H2 : Prop := ∀ p : List ℕ, Odd p.length → p.reverse = p → Avoidable p → KAvoidable 4 p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2005_05505.main := by
  intro h1 h2 p hrev hav
  rcases Nat.even_or_odd p.length with hev | hodd
  · exact h1 p hev hrev hav
  · exact h2 p hodd hrev hav

end OMA.R_arxiv_2005_05505_R1
