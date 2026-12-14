import FormalConjectures.ErdosProblems.«1201»

/-!
# Split at `1 / 2 ≤ ε` vs. `0 < ε < 1 / 2` for Erdős Problem 1201 (`R4`)

Splits `Erdos1201.erdos_1201` (`∀ ε > 0, ∀ η > 0, ...`) into:
- `H1`: large tolerance regime (`1 / 2 ≤ ε`),
- `H2`: small tolerance regime (`0 < ε < 1 / 2`).
-/

namespace OMA.R_Erdos1201_erdos_1201_R4

open Filter Erdos1201
open scoped Classical

/-- Regime `1 / 2 ≤ ε` of Erdős Problem 1201. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 / 2 ≤ ε → ∀ η : EReal, 0 < η → ∃ k : ℕ,
    atTop.liminf (fun x : ℕ =>
      (((Nat.count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal)

/-- Regime `0 < ε < 1 / 2` of Erdős Problem 1201. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η : EReal, 0 < η → ∃ k : ℕ,
    atTop.liminf (fun x : ℕ =>
      (((Nat.count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal)

theorem main : H1 → H2 → type_of% @Erdos1201.erdos_1201 := by
  intro h1 h2 ε hε η hη
  by_cases hεhalf : 1 / 2 ≤ ε
  · exact h1 ε hεhalf η hη
  · exact h2 ε hε (lt_of_not_ge hεhalf) η hη

end OMA.R_Erdos1201_erdos_1201_R4
