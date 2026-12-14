import FormalConjectures.Paper.RiemannZetaMoments

/-!
# Low-Moment (`k ≤ 2`) vs. Higher-Moment (`3 ≤ k`) Split for Keating–Snaith (`R1`)

Splits `RiemannZetaMoments.moment_isEquivₖ` at the classical threshold `k = 2`:
- `H1`: Proved low-moment cases `k ≤ 2` (`k = 0`, Hardy–Littlewood `k = 1`, Ingham `k = 2`).
- `H2`: Open higher-moment cases `3 ≤ k` (sixth moment and above).
-/

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_122_R1

open Filter Asymptotics RiemannZetaMoments
open scoped Nat

/-- Classical low-moment regime (`k ≤ 2`) of Keating–Snaith. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2 → moment k ~[atTop]
    fun T ↦ (arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) *
      T.log ^ (k ^ 2)

/-- Open higher-moment regime (`3 ≤ k`) of Keating–Snaith. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → moment k ~[atTop]
    fun T ↦ (arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) *
      T.log ^ (k ^ 2)

theorem main : H1 → H2 → type_of% @RiemannZetaMoments.moment_isEquivₖ := by
  intro h1 h2 k
  by_cases hk : k ≤ 2
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_RiemannZetaMoments_moment_isEquiv_122_R1
