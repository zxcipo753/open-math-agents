import FormalConjectures.ErdosProblems.«979»

/-!
# Classical `k = 2` (Erdős 1937) vs. Open `3 ≤ k` Split for Erdős Problem 979 (`R3`)

Splits `Erdos979.erdos_979` (`k ≥ 2`) at Erdős's 1937 theorem for sums of two prime squares:
- `H1`: Proved base case `k = 2` (`limsup f_2(n) = ∞`).
- `H2`: Open higher-power regime `3 ≤ k`.
-/

namespace OMA.R_Erdos979_erdos_979_R3

open Erdos979

/-- Classical proved case `k = 2` (sums of two squares of primes). -/
def H1 : Prop :=
  Filter.limsup (fun n => (solutionSet n 2).encard) Filter.atTop = ⊤

/-- Open higher-power regime (`3 ≤ k`) of Erdős Problem 979. -/
def H2 : Prop :=
  ∀ k ≥ 3, Filter.limsup (fun n => (solutionSet n k).encard) Filter.atTop = ⊤

theorem main : H1 → H2 → type_of% @Erdos979.erdos_979 := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst hk2
    exact h1
  · exact h2 k (by omega)

end OMA.R_Erdos979_erdos_979_R3
