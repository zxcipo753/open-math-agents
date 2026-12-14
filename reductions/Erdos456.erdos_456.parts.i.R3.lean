import FormalConjectures.ErdosProblems.«456»

/-!
# Trivial Upper Bound and Even-Odd Lower-Density Split of Erdos Problem 456 (Part i)

Unconditionally proves `(count (fun n => m n < p n) N : ℝ) / N ≤ 1` for all `N ≥ 1`,
and splits the matching `1 - ε` lower-density bound into even `N` and odd `N`.
-/

namespace OMA.R_Erdos456_erdos_456_parts_i_R3

open Nat Filter Erdos456
open scoped Topology Classical

/-- Lower density bound `1 - ε` along even cutoffs `N`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, Even N →
    1 - ε < (count (fun n ↦ m n < p n) N : ℝ) / (N : ℝ)

/-- Lower density bound `1 - ε` along odd cutoffs `N`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, Odd N →
    1 - ε < (count (fun n ↦ m n < p n) N : ℝ) / (N : ℝ)

theorem main : H1 → H2 → type_of% @Erdos456.erdos_456.parts.i := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ N : ℕ in atTop,
      1 - ε < (count (fun n ↦ m n < p n) N : ℝ) / (N : ℝ) ∧ 1 ≤ N := by
    filter_upwards [h1 ε hε, h2 ε hε, eventually_ge_atTop 1] with N hN1 hN2 hN_ge
    refine ⟨?_, hN_ge⟩
    rcases Nat.even_or_odd N with he | ho
    · exact hN1 he
    · exact hN2 ho
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨hlo, hN1⟩
  have hle_nat : count (fun n ↦ m n < p n) N ≤ N := Nat.count_le _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hup : (count (fun n ↦ m n < p n) N : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast hle_nat
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos456_erdos_456_parts_i_R3
