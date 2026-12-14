import FormalConjectures.ErdosProblems.«812»

/-!
Splits the quadratic Ramsey-difference lower bound `R(n + 1) - R(n) ≫ n ^ 2` across
even (`n = 2 * k`) and odd (`n = 2 * k + 1`) indices with max-constant recombination.
-/

namespace OMA.R_Erdos812_erdos_812_parts_ii_R2

open Combinatorics Filter Asymptotics Erdos812

/-- Lower bound along even indices `n = 2 * k`. -/
def H1 : Prop :=
  (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ) ^ 2) =O[atTop]
    (fun k : ℕ ↦ (hypergraphRamsey 2 (2 * k + 1) : ℝ) - (hypergraphRamsey 2 (2 * k) : ℝ))

/-- Lower bound along odd indices `n = 2 * k + 1`. -/
def H2 : Prop :=
  (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) ^ 2) =O[atTop]
    (fun k : ℕ ↦ (hypergraphRamsey 2 (2 * k + 2) : ℝ) - (hypergraphRamsey 2 (2 * k + 1) : ℝ))

theorem main : H1 → H2 → type_of% @Erdos812.erdos_812.parts.ii := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Asymptotics.isBigO_iff] at h1 h2 ⊢
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hc1
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hc2
  refine ⟨max c1 c2, Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact le_trans (hN1 k (by omega))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact le_trans (hN2 k (by omega))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end OMA.R_Erdos812_erdos_812_parts_ii_R2
