import FormalConjectures.ErdosProblems.«425»

/-!
# Positive Boundedness and Limsup-Liminf Collapse Split of Erdos Problem 425 (Part i)

Separates eventual positivity and upper boundedness of the normalized pair-product
extremal excess from equality of its limsup and liminf (`limsup ≤ liminf`), proving
convergence to a strictly positive limit via `tendsto_of_le_liminf_of_limsup_le`.
-/

namespace OMA.R_Erdos425_erdos_425_parts_i_R3

open Filter Erdos425
open scoped Topology

/-- Eventual positive lower bound and eventual upper bound on the normalized excess. -/
def H1 : Prop :=
  (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
    c₀ ≤ ((pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) /
      ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2))) ∧
  atTop.IsBoundedUnder (· ≤ ·)
    (fun n : ℕ => ((pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) /
      ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)))

/-- Oscillation collapse `limsup ≤ liminf`. -/
def H2 : Prop :=
  limsup (fun n : ℕ => ((pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) /
      ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2))) atTop ≤
  liminf (fun n : ℕ => ((pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) /
      ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2))) atTop

theorem main : H1 → H2 → type_of% @Erdos425.erdos_425.parts.i := by
  intro h1 h2
  rcases h1 with ⟨⟨c₀, hc₀, hlo⟩, hbdd_up⟩
  let g : ℕ → ℝ := fun n =>
    ((pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) /
      ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2))
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) g := ⟨c₀, hlo⟩
  have hlim_ge : c₀ ≤ liminf g atTop :=
    le_liminf_of_le hbdd_up.isCoboundedUnder_ge hlo
  refine ⟨liminf g atTop, lt_of_lt_of_le hc₀ hlim_ge, ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le le_rfl h2 hbdd_up hbdd_lo

end OMA.R_Erdos425_erdos_425_parts_i_R3
