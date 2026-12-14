import OMAStatements.S_arxiv_2207_02509

/-!
Reduction R1 for `arxiv-2207.02509`.

Splits congruent primes `p ≡ 1 (mod 8)` by residue modulo `16`:
* `H1`: primes `p ≡ 1 (mod 16)`;
* `H2`: primes `p ≡ 9 (mod 16)`.
-/

namespace OMA.R_arxiv_2207_02509_R2

open OMA.S_arxiv_2207_02509

/-- Every congruent prime `p ≡ 1 (mod 16)` is reflecting-congruent. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 1 → IsCongruent p → IsReflectingCongruent p

/-- Every congruent prime `p ≡ 9 (mod 16)` is reflecting-congruent. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 9 → IsCongruent p → IsReflectingCongruent p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2207_02509.main := by
  intro h1 h2 p hp h8 hcong
  have h16 : p % 16 = 1 ∨ p % 16 = 9 := by omega
  rcases h16 with h1m | h9m
  · exact h1 p hp h1m hcong
  · exact h2 p hp h9m hcong

end OMA.R_arxiv_2207_02509_R2
