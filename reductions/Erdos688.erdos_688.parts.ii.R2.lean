import FormalConjectures.ErdosProblems.«688»

/-!
# Reduction for Erdős Problem 688, Part (ii)

We split `epsilonFunction =o[atTop] 1` into even (`H1`) and odd (`H2`) integer thresholds `n`,
combining their eventual `ε`-bounds via `Filter.Eventually.and`.
-/

namespace OMA.R_Erdos688_erdos_688_parts_ii_R2

open Filter

def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, Even n → |Erdos688.epsilonFunction n| ≤ c

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, Odd n → |Erdos688.epsilonFunction n| ≤ c

theorem main : H1 → H2 → type_of% @Erdos688.erdos_688.parts.ii := by
  intro h1 h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h1 c hc, h2 c hc] with n hn1 hn2
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  rcases Nat.even_or_odd n with hev | hodd
  · exact hn1 hev
  · exact hn2 hodd

end OMA.R_Erdos688_erdos_688_parts_ii_R2
