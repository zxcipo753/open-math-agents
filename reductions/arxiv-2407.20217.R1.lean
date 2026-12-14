import OMAStatements.S_arxiv_2407_20217
import Mathlib

namespace OMA.R_arxiv_2407_20217_R1

open OMA.S_arxiv_2407_20217

/-- Small-order contraction regime (`1 ≤ n ≤ 10`): reliability maximizers among connected
multigraphs with `n` vertices and `n + 5` edges are balanced weak subdivisions (contractions)
of the Petersen graph. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph n (n + 5), ConnectedWith G Finset.univ →
      (∀ H : MultiGraph n (n + 5), ConnectedWith H Finset.univ →
        reliability H p ≤ reliability G p) →
      BalancedWeakSubdivision G

/-- Subdivision regime (`n ≥ 11`): reliability maximizers among connected multigraphs with
`n` vertices and `n + 5` edges are balanced subdivisions of the Petersen graph. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph n (n + 5), ConnectedWith G Finset.univ →
      (∀ H : MultiGraph n (n + 5), ConnectedWith H Finset.univ →
        reliability H p ≤ reliability G p) →
      BalancedWeakSubdivision G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_20217.main := by
  intro h1 h2 n hn p hp0 hp1 G hconn hmax
  by_cases h10 : n ≤ 10
  · exact h1 n hn h10 p hp0 hp1 G hconn hmax
  · exact h2 n (by omega) p hp0 hp1 G hconn hmax

end OMA.R_arxiv_2407_20217_R1
