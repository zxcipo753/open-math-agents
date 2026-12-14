import FormalConjectures.OpenQuantumProblems.«23»


/-!
Reduction R3 for `OpenQuantumProblem23.sicPOVMs`.
-/

namespace OMA.R_OpenQuantumProblem23_sicPOVMs_R3

open OpenQuantumProblem23

def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d % 3 = 0 → HasSICPOVM d

def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d % 3 = 1 → HasSICPOVM d

def H3 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d % 3 = 2 → HasSICPOVM d

theorem main : H1 → H2 → H3 → type_of% @OpenQuantumProblem23.sicPOVMs := by
  intro h0 h1 h2 d hd
  by_cases r0 : d % 3 = 0
  · exact h0 d hd r0
  · by_cases r1 : d % 3 = 1
    · exact h1 d hd r1
    · exact h2 d hd (by omega)

end OMA.R_OpenQuantumProblem23_sicPOVMs_R3
