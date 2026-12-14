import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1

/-!
# Parity Split (`Even k` vs. `Odd k`) for `Erdos1094.erdos_1094.R1.H1.R1.H1`

Combines upper-bound constants via `max K₁ K₂` to split the binomial-coefficient minimum-prime-factor
finiteness step `Erdos1094.erdos_1094.R1.H1.R1.H1` cleanly by the parity of `k`:
- `H1`: even `k` (`2 ≤ k`, `Even k`);
- `H2`: odd `k` (`1 ≤ k`, `Odd k`).
-/

namespace OMA.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R2

/-- Even `k` exceptions (`Even k`, `0 < k`). -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, 0 < k → Even k → 2 * k ≤ n → k * k ≤ n →
    (n.choose k).minFac > max (n / k) k → k ≤ K

/-- Odd `k` exceptions (`Odd k`, `0 < k`). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, 0 < k → Odd k → 2 * k ≤ n → k * k ≤ n →
    (n.choose k).minFac > max (n / k) k → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H1 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, fun n k hk h2k hkk hmin => ?_⟩
  rcases Nat.even_or_odd k with hev | hodd
  · exact le_trans (h₁ n k hk hev h2k hkk hmin) (le_max_left K₁ K₂)
  · exact le_trans (h₂ n k hk hodd h2k hkk hmin) (le_max_right K₁ K₂)

end OMA.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R2
