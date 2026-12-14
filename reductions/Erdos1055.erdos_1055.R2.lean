import FormalConjectures.ErdosProblems.«1055»

/-!
# Reduction for Erdős Problem 1055

We split the Erdős–Selfridge prime class parameter `r : ℕ+` into:
* `H1`: class `r = 1` (primes `p` with `p + 1` being `3`-smooth, i.e., `2^a * 3^b - 1`),
* `H2`: higher classes `2 ≤ r`.
-/

namespace OMA.R_Erdos1055_erdos_1055_R2

def H1 : Prop :=
  {p : ℕ | p.Prime ∧ Erdos1055.IsOfClass 1 p}.Infinite

def H2 : Prop :=
  ∀ r : ℕ+, 2 ≤ (r : ℕ) → {p : ℕ | p.Prime ∧ Erdos1055.IsOfClass r p}.Infinite

theorem main : H1 → H2 → type_of% @Erdos1055.erdos_1055 := by
  intro h1 h2 r
  by_cases hr1 : r = 1
  · subst hr1
    exact h1
  · have hr2 : 2 ≤ (r : ℕ) := by
      have hpos : 1 ≤ (r : ℕ) := r.pos
      have hne : (r : ℕ) ≠ 1 := fun h => hr1 (Subtype.ext h)
      omega
    exact h2 r hr2

end OMA.R_Erdos1055_erdos_1055_R2
