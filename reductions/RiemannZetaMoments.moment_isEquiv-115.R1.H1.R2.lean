import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1

/-!
# Split of Keating–Snaith Moment Asymptotic (`RiemannZetaMoments.moment_isEquiv-115.R1.H1`) into Classical (`k ≤ 2`) vs. Higher Moments (`3 ≤ k`)

Separates the all-`k` Keating–Snaith asymptotic in `RiemannZetaMoments.moment_isEquiv-115.R1.H1`
into the classically known regime `k ≤ 2` (trivial `k = 0`, Hardy–Littlewood `k = 1`, Ingham
`k = 2`) and the open higher-moment regime `3 ≤ k`.
-/

open Complex Filter Real Asymptotics RiemannZetaMoments
open scoped Nat

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R2

/-- Classical low-moment regime (`k ≤ 2`): trivial `k = 0`, Hardy–Littlewood `k = 1`, and Ingham `k = 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2 → moment k ~[atTop]
    fun T : ℝ => (arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) *
      T.log ^ (k ^ 2)

/-- Open higher-moment regime (`3 ≤ k`): sixth and higher moments of the Riemann zeta function. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → moment k ~[atTop]
    fun T : ℝ => (arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) *
      T.log ^ (k ^ 2)

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H1 := by
  intro h1 h2 k
  by_cases hk : k ≤ 2
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R2
