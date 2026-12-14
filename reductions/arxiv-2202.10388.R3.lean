import OMAStatements.S_arxiv_2202_10388

/-!
# Reduction for arXiv:2202.10388

We split the polynomial Ramsey bound `R(H, K_n) = O(n^k)` cleanly at `k = 1`:
* `H1`: linear Ramsey exponent `k = 1` (trees and unicyclic connected graphs `|E| - |V| ≤ -1`),
* `H2`: higher polynomial exponents `2 ≤ k`.
-/

namespace OMA.R_arxiv_2202_10388_R3

def H1 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ (((1 : ℕ) + 1).choose 2 : ℤ) - 2) →
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (OMA.S_arxiv_2202_10388.ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ (1 : ℕ))

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (OMA.S_arxiv_2202_10388.ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2202_10388.main := by
  intro h1 h2 k hk m H hconn hdeg
  by_cases hk1 : k = 1
  · subst hk1
    exact h1 m H hconn hdeg
  · exact h2 k (by omega) m H hconn hdeg

end OMA.R_arxiv_2202_10388_R3
