import FormalConjectures.ErdosProblems.«1106»

/-!
Splits the eventual lower bound `#(∏ i ∈ Icc 1 n, partitionNumber i).primeFactors > n`
across even (`n = 2 * k`) and odd (`n = 2 * k + 1`) cutoffs.
-/

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R3

open Nat Finset Filter

/-- Eventual bound along even cutoffs `n = 2 * k`. -/
def H1 : Prop :=
  ∀ᶠ k in atTop, #(∏ i ∈ Icc 1 (2 * k), partitionNumber i).primeFactors > 2 * k

/-- Eventual bound along odd cutoffs `n = 2 * k + 1`. -/
def H2 : Prop :=
  ∀ᶠ k in atTop, #(∏ i ∈ Icc 1 (2 * k + 1), partitionNumber i).primeFactors > 2 * k + 1

theorem main : H1 → H2 → type_of% @Erdos1106.erdos_1106.parts.ii := by
  intro h1 h2
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp h1
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp h2
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_Erdos1106_erdos_1106_parts_ii_R3
