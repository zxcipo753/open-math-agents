import OMAStatements.S_arxiv_2006_09580

/-!
Reduction R1 for `arxiv-2006.09580`.

Splits the codimension formula for numerical-semigroup strata by parity of the marked-point count `n`:
* `H1`: even `n`;
* `H2`: odd `n`.
-/

namespace OMA.R_arxiv_2006_09580_R1

open Finset Polynomial OMA.S_arxiv_2006_09580
open scoped BigOperators

/-- Predicted codimension formula for nonempty strata with even `n`. -/
def H1 : Prop :=
  ∀ (n d c : ℕ), Even n → ∀ (S : AddSubmonoid ℕ) (k : List ℕ),
    k.length = n → k.Pairwise (· < ·) → (∀ a ∈ k, 0 < a) →
    (∀ x, c ≤ x → x ∈ S) → (∀ c' < c, ∃ x, c' ≤ x ∧ x ∉ S) →
    max n (2 * (gapsBelow S c).card - 2) ≤ d →
    (Stratum n d S k).Nonempty →
    (codimension (Stratum n d S k) : ℤ) = predicted S k c

/-- Predicted codimension formula for nonempty strata with odd `n`. -/
def H2 : Prop :=
  ∀ (n d c : ℕ), Odd n → ∀ (S : AddSubmonoid ℕ) (k : List ℕ),
    k.length = n → k.Pairwise (· < ·) → (∀ a ∈ k, 0 < a) →
    (∀ x, c ≤ x → x ∈ S) → (∀ c' < c, ∃ x, c' ≤ x ∧ x ∉ S) →
    max n (2 * (gapsBelow S c).card - 2) ≤ d →
    (Stratum n d S k).Nonempty →
    (codimension (Stratum n d S k) : ℤ) = predicted S k c

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2006_09580.main := by
  intro h1 h2 n d c S k hlen hpw hpos hcond hmin hd hne
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n d c hev S k hlen hpw hpos hcond hmin hd hne
  · exact h2 n d c hodd S k hlen hpw hpos hcond hmin hd hne

end OMA.R_arxiv_2006_09580_R1
