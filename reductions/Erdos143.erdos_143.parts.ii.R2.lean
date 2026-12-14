import FormalConjectures.ErdosProblems.«143»

/-!
# Bounded-Prefix and Strictly-Positive-Tail Decomposition for Erdős 143 Part (ii) (`R2`)

Splits `Summable (fun x : A ↦ 1 / (x * Real.log x))` for any `WellSeparatedSet A` via indicator
functions at the cutoff `x = 4`:
- `H1`: Bounded prefix `x ≤ 4` (where `A ∩ Set.Iic 4` is finite).
- `H2`: Tail `4 < x` (where `0 < x` and `0 < Real.log x`, so every term is strictly positive).

Recombines unconditionally via `Summable.add`.
-/

namespace OMA.R_Erdos143_erdos_143_parts_ii_R2

open Erdos143

/-- Summability of the bounded-prefix terms `x ≤ 4` in a well-separated set. -/
def H1 : Prop :=
  ∀ A : Set ℝ, WellSeparatedSet A →
    Summable (fun x : A => if (x : ℝ) ≤ 4 then 1 / ((x : ℝ) * Real.log (x : ℝ)) else 0)

/-- Summability of the strictly-positive tail terms `4 < x` in a well-separated set. -/
def H2 : Prop :=
  ∀ A : Set ℝ, WellSeparatedSet A →
    Summable (fun x : A => if 4 < (x : ℝ) then 1 / ((x : ℝ) * Real.log (x : ℝ)) else 0)

theorem main : H1 → H2 → type_of% @Erdos143.erdos_143.parts.ii := by
  intro h1 h2 A hA
  have hsum := (h1 A hA).add (h2 A hA)
  refine hsum.congr (fun x => ?_)
  by_cases hx : (x : ℝ) ≤ 4
  · simp [hx, not_lt_of_ge hx]
  · simp [hx, lt_of_not_ge hx]

end OMA.R_Erdos143_erdos_143_parts_ii_R2
