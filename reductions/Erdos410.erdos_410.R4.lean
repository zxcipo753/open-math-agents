import FormalConjectures.ErdosProblems.«410»

/-!
# Prime, Even-Composite, and Odd-Composite Split of Erdos Problem 410

Splits super-exponential divergence of iterated sum-of-divisors orbits `((σ^[k] n)^(1/k)) → ∞`
into prime seeds, even composite seeds, and odd composite seeds.
-/

namespace OMA.R_Erdos410_erdos_410_R4

open Filter ArithmeticFunction

/-- Prime starting values `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime →
    Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop

/-- Even composite starting values `n > 1`. -/
def H2 : Prop :=
  ∀ n > 1, ¬ n.Prime → Even n →
    Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop

/-- Odd composite starting values `n > 1`. -/
def H3 : Prop :=
  ∀ n > 1, ¬ n.Prime → Odd n →
    Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop

theorem main : H1 → H2 → H3 → type_of% @Erdos410.erdos_410 := by
  intro h1 h2 h3 n hn
  by_cases hp : n.Prime
  · exact h1 n hp
  · rcases Nat.even_or_odd n with hev | hodd
    · exact h2 n hn hp hev
    · exact h3 n hn hp hodd

end OMA.R_Erdos410_erdos_410_R4
