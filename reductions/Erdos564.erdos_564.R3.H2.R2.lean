import OMAReductions.R_Erdos564_erdos_564_R3

/-!
# Floor-Division Elimination via Monotonicity and Multiple-Subsequence Reduction for Erdős Problem 564 (`R3.H2`)

Reduces the integer double-exponential core `Erdos564.erdos_564.R3.H2`
(`∃ c > 0, ∃ N, ∀ n ≥ N, 2 ^ 2 ^ (n / c) ≤ hypergraphRamsey 3 n`) to two clean components:
- `H1`: monotonicity of 3-uniform hypergraph Ramsey numbers
  (`∀ m n, m ≤ n → hypergraphRamsey 3 m ≤ hypergraphRamsey 3 n`);
- `H2`: the floor-division-free subsequence bound on multiples of `c`
  (`∃ c > 0, ∃ K, ∀ k ≥ K, 2 ^ 2 ^ k ≤ hypergraphRamsey 3 (c * k)`).
-/

namespace OMA.R_Erdos564_erdos_564_R3_H2_R2

open Combinatorics

/-- Monotonicity of 3-uniform diagonal hypergraph Ramsey numbers. -/
def H1 : Prop :=
  ∀ m n : ℕ, m ≤ n → hypergraphRamsey 3 m ≤ hypergraphRamsey 3 n

/-- Floor-division-free double-exponential lower bound along multiples `c * k`. -/
def H2 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 ^ 2 ^ k ≤ hypergraphRamsey 3 (c * k)

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R3.H2 := by
  intro hmono hsub
  obtain ⟨c, hc, K, hK⟩ := hsub
  refine ⟨c, hc, c * K, fun n hn => ?_⟩
  have hk : K ≤ n / c := (Nat.le_div_iff_mul_le hc).mpr (by rwa [mul_comm])
  have hmul_le : c * (n / c) ≤ n := Nat.mul_div_le n c
  exact le_trans (hK (n / c) hk) (hmono (c * (n / c)) n hmul_le)

end OMA.R_Erdos564_erdos_564_R3_H2_R2
