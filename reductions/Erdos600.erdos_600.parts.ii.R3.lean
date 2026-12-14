import FormalConjectures.ErdosProblems.«600»

/-!
# Base Case r = 2 and Parity Split of Erdos Problem 600 (Part ii)

Separates the base ratio `e(n, 3) / e(n, 2) → 1` from higher odd (`r ≥ 3`) and even (`r ≥ 4`)
triangle-multiplicity thresholds.
-/

namespace OMA.R_Erdos600_erdos_600_parts_ii_R3

open Filter Erdos600
open scoped Topology

/-- Base case `r = 2`: `eFunction n 3 / eFunction n 2 → 1`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ ↦ (eFunction n 3 : ℝ) / (eFunction n 2 : ℝ)) atTop (𝓝 1)

/-- Higher odd values `r ≥ 3`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → Odd r →
    Tendsto (fun n : ℕ ↦ (eFunction n (r + 1) : ℝ) / (eFunction n r : ℝ)) atTop (𝓝 1)

/-- Higher even values `r ≥ 4`. -/
def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → Even r →
    Tendsto (fun n : ℕ ↦ (eFunction n (r + 1) : ℝ) / (eFunction n r : ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @Erdos600.erdos_600.parts.ii := by
  intro h1 h2 h3 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h1
  · rcases Nat.even_or_odd r with hev | hodd
    · exact h3 r (by obtain ⟨m, hm⟩ := hev; omega) hev
    · exact h2 r (by omega) hodd

end OMA.R_Erdos600_erdos_600_parts_ii_R3
