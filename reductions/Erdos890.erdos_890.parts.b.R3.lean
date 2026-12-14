import FormalConjectures.ErdosProblems.«890»

/-!
# Single-Term (`k = 1`) vs. Multi-Term (`2 ≤ k`) Split for Erdős Problem 890 Part (b) (`R3`)

Splits `Erdos890.erdos_890.parts.b` (`∀ k ≥ 1`) into:
- `H1`: Single-integer base case `k = 1` (classical Hardy–Ramanujan / maximal `ω(n)` order).
- `H2`: Consecutive-block regime `2 ≤ k`.
-/

namespace OMA.R_Erdos890_erdos_890_parts_b_R3

open Filter Finset Real
open scoped ArithmeticFunction.omega

/-- Base case `k = 1` of Erdős Problem 890 Part (b). -/
def H1 : Prop :=
  limsup (fun n ↦ (∑ i ∈ range 1, (ω (n + i) : EReal)) * (log (log n) / log n)) atTop = 1

/-- Multi-term consecutive-block regime `2 ≤ k` of Erdős Problem 890 Part (b). -/
def H2 : Prop :=
  ∀ k ≥ 2, limsup (fun n ↦ (∑ i ∈ range k, (ω (n + i) : EReal)) * (log (log n) / log n)) atTop = 1

theorem main : H1 → H2 → type_of% @Erdos890.erdos_890.parts.b := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1; exact h1
  · exact h2 k (by omega)

end OMA.R_Erdos890_erdos_890_parts_b_R3
