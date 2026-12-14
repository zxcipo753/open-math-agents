import FormalConjectures.ErdosProblems.«382»

/-!
# Monotonicity Collapse and Odd-Gap Reduction of Erdos Problem 382 (Part ii)

Uses monotonicity of `k ≤ v - u` in `k` to collapse `k ∈ {0, 1, 2}` to `k = 2` and every
even `k ≥ 4` to odd `k + 1`, leaving only `k = 2` and odd `k ≥ 3`.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R4

open Erdos382

/-- Existence of a repeated-largest-prime interval of width at least 2. -/
def H1 : Prop :=
  ∃ u v : ℕ, LargestPrimeRepeated u v ∧ 2 ≤ v - u

/-- Existence of repeated-largest-prime intervals of arbitrarily large odd width `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

theorem main : H1 → H2 → type_of% @Erdos382.erdos_382.parts.ii := by
  intro h1 h2 k
  by_cases hk2 : k ≤ 2
  · rcases h1 with ⟨u, v, huv, h2le⟩
    exact ⟨u, v, huv, le_trans hk2 h2le⟩
  · rcases Nat.even_or_odd k with hev | hodd
    · rcases h2 (k + 1) (by omega) hev.add_one with ⟨u, v, huv, hle⟩
      exact ⟨u, v, huv, by omega⟩
    · exact h2 k (by omega) hodd

end OMA.R_Erdos382_erdos_382_parts_ii_R4
