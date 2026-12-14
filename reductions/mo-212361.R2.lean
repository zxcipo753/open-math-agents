import OMAStatements.S_mo_212361

/-!
# Reduce mo-212361 by splitting the diagonal-crossing asymptotic into even and odd polygon sizes

Splits convergence of `fewestCrossings n / n^4` to `1 / 24` into the even-vertex subsequence
`n = 2k` (`H1`) and the odd-vertex subsequence `n = 2k + 1` (`H2`).
-/

namespace OMA.R_mo_212361_R2

open OMA.S_mo_212361 Filter

/-- Convergence of `fewestCrossings (2k) / (2k)^4` to `1 / 24` along even polygon sizes. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => (fewestCrossings (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) ^ 4)
    atTop (nhds (1 / 24 : ℝ))

/-- Convergence of `fewestCrossings (2k + 1) / (2k + 1)^4` to `1 / 24` along odd polygon sizes. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (fewestCrossings (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4)
    atTop (nhds (1 / 24 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_212361.main := by
  intro h1 h2
  unfold H1 at h1; unfold H2 at h2; rw [Metric.tendsto_atTop] at h1 h2 ⊢
  intro ε hε
  rcases h1 ε hε with ⟨N₁, hN₁⟩
  rcases h2 ε hε with ⟨N₂, hN₂⟩
  refine ⟨2 * max N₁ N₂ + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : N₁ ≤ k := by omega
    simpa [two_mul] using hN₁ k hk
  · have hk : N₂ ≤ k := by omega
    exact hN₂ k hk

end OMA.R_mo_212361_R2
