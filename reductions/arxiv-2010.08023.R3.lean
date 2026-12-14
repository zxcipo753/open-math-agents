import OMAStatements.S_arxiv_2010_08023

/-!
# Reduction for arXiv:2010.08023

We unconditionally note that every prime `n ≥ 3` is odd (`n % 4 = 1 ∨ n % 4 = 3`) and split
the generalized repunit prime conjecture modulo `4`:
* `H1`: primes `n ≡ 1 (mod 4)`,
* `H2`: primes `n ≡ 3 (mod 4)`.
-/

namespace OMA.R_arxiv_2010_08023_R3

private lemma odd_prime_mod_four {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) :
    n % 4 = 1 ∨ n % 4 = 3 := by
  rcases hn.eq_two_or_odd with rfl | hodd
  · omega
  · omega

def H1 : Prop :=
  ∀ n : ℕ, n.Prime → 3 ≤ n → n % 4 = 1 →
    {p : ℕ | p.Prime ∧ (∑ i ∈ Finset.range n, p ^ i).Prime}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, n.Prime → 3 ≤ n → n % 4 = 3 →
    {p : ℕ | p.Prime ∧ (∑ i ∈ Finset.range n, p ^ i).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_08023.main := by
  intro h1 h2 n hn h3
  rcases odd_prime_mod_four hn h3 with h1m | h3m
  · exact h1 n hn h3 h1m
  · exact h2 n hn h3 h3m

end OMA.R_arxiv_2010_08023_R3
