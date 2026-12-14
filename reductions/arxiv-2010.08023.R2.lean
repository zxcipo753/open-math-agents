import OMAStatements.S_arxiv_2010_08023

/-!
Reduction R2 for `arxiv-2010.08023`.

Splits the Bateman-Horn repunit-prime infinitude conjecture for odd primes `n ≥ 3` by `n mod 4`:
* `H1`: odd primes `n ≥ 3` with `n % 4 = 1`;
* `H2`: odd primes `n ≥ 3` with `n % 4 = 3`.
-/

namespace OMA.R_arxiv_2010_08023_R2

open OMA.S_arxiv_2010_08023

/-- Infinitude of primes `p` with `1 + p + ... + p^{n-1}` prime for `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → 3 ≤ n → n % 4 = 1 →
    {p : ℕ | p.Prime ∧ (∑ i ∈ Finset.range n, p ^ i).Prime}.Infinite

/-- Infinitude of primes `p` with `1 + p + ... + p^{n-1}` prime for `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Prime → 3 ≤ n → n % 4 = 3 →
    {p : ℕ | p.Prime ∧ (∑ i ∈ Finset.range n, p ^ i).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_08023.main := by
  intro h1 h2 n hn hn3
  have hodd : n % 2 = 1 := by
    rcases hn.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod with h1m | h3m
  · exact h1 n hn hn3 h1m
  · exact h2 n hn hn3 h3m

end OMA.R_arxiv_2010_08023_R2
