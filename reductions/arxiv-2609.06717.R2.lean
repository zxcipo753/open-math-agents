import OMAStatements.S_arxiv_2609_06717
import Mathlib

/-!
# Small-k and Parity-of-n Split of Pattern-Avoidance Monotonicity (arxiv-2609.06717)

Splits `avoidanceCount n k ≤ avoidanceCount (n + 1) k` (`n ≥ 1`) into small `k ≤ 1`,
higher `k ≥ 2` at even `n ≥ 2`, and higher `k ≥ 2` at odd `n ≥ 1`.
-/

namespace OMA.R_arxiv_2609_06717_R2

open OMA.S_arxiv_2609_06717

/-- Small parameters `k ≤ 1` (`n ≥ 1`). -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k ≤ 1 → avoidanceCount n k ≤ avoidanceCount (n + 1) k

/-- Higher parameters `k ≥ 2` at even `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → Even n → 2 ≤ k → avoidanceCount n k ≤ avoidanceCount (n + 1) k

/-- Higher parameters `k ≥ 2` at odd `n ≥ 1`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → Odd n → 2 ≤ k → avoidanceCount n k ≤ avoidanceCount (n + 1) k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_06717.main := by
  intro h1 h2 h3 n k hn
  rcases le_or_gt k 1 with hk | hk
  · exact h1 n k hn hk
  · rcases Nat.even_or_odd n with hev | hodd
    · exact h2 n k (by obtain ⟨m, hm⟩ := hev; omega) hev hk
    · exact h3 n k hn hodd hk

end OMA.R_arxiv_2609_06717_R2
