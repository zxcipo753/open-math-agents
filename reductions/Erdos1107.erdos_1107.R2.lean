import FormalConjectures.ErdosProblems.«1107»

/-!
# Powerful-Base and Parity Split of Erdos Problem 1107

Separates the solved `r = 2` powerful-number case from higher odd (`r ≥ 3`) and even (`r ≥ 4`)
powers for representations as sums of at most `r + 1` `r`-powerful numbers.
-/

namespace OMA.R_Erdos1107_erdos_1107_R2

open Filter Erdos1107

/-- The `r = 2` powerful-number case. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, SumOfRPowerful 2 n

/-- Odd exponents `r ≥ 3`. -/
def H2 : Prop :=
  ∀ r ≥ 3, Odd r → ∀ᶠ n : ℕ in atTop, SumOfRPowerful r n

/-- Even exponents `r ≥ 4`. -/
def H3 : Prop :=
  ∀ r ≥ 4, Even r → ∀ᶠ n : ℕ in atTop, SumOfRPowerful r n

theorem main : H1 → H2 → H3 → type_of% @Erdos1107.erdos_1107 := by
  intro h1 h2 h3 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h1
  · rcases Nat.even_or_odd r with hev | hodd
    · exact h3 r (by obtain ⟨k, hk⟩ := hev; omega) hev
    · exact h2 r (by omega) hodd

end OMA.R_Erdos1107_erdos_1107_R2
