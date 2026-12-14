import FormalConjectures.ErdosProblems.«685»

/-!
Unconditionally discharges `1 / 2 ≤ ε` (where the interval `(n ^ ε, n ^ (1 - ε)]` is empty
for all `n ≥ 2`) and splits `0 < ε < 1 / 2` across the geometric midpoint `√n`.
-/

namespace OMA.R_Erdos685_erdos_685_parts_i_R4

open Filter Erdos685
open scoped ArithmeticFunction.omega

/-- Lower half `n ^ ε < k ≤ √n` for `0 < ε < 1 / 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ Real.sqrt (n : ℝ) →
      |(ω (n.choose k) : ℝ) - (k : ℝ) * primeRecipSum k n| ≤
        δ * ((k : ℝ) * primeRecipSum k n)

/-- Upper half `√n < k ≤ n ^ (1 - ε)` for `0 < ε < 1 / 2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    Real.sqrt (n : ℝ) < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      |(ω (n.choose k) : ℝ) - (k : ℝ) * primeRecipSum k n| ≤
        δ * ((k : ℝ) * primeRecipSum k n)

theorem main : H1 → H2 → type_of% @Erdos685.erdos_685.parts.i := by
  intro h1 h2 ε hε δ hδ
  by_cases hhalf : ε < 1 / 2
  · filter_upwards [h1 ε hε hhalf δ hδ, h2 ε hε hhalf δ hδ] with n hn1 hn2
    intro k hk1 hk2
    by_cases hmid : (k : ℝ) ≤ Real.sqrt (n : ℝ)
    · exact hn1 k hk1 hmid
    · exact hn2 k (lt_of_not_ge hmid) hk2
  · refine Filter.eventually_atTop.mpr ⟨2, fun n hn k hk1 hk2 => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hexp : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    linarith

end OMA.R_Erdos685_erdos_685_parts_i_R4
