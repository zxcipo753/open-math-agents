import FormalConjectures.ErdosProblems.«151»


/-!
Reduction R4 for `Erdos151.erdos_151`.
-/

namespace OMA.R_Erdos151_erdos_151_R4

open Erdos151 SimpleGraph

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 0 → cliqueTransversalNumber G ≤ n - H n

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 1 → cliqueTransversalNumber G ≤ n - H n

theorem main : H1 → H2 → type_of% @Erdos151.erdos_151 := by
  intro hev hodd n G
  by_cases hp : n % 2 = 0
  · exact hev n G hp
  · exact hodd n G (by omega)

end OMA.R_Erdos151_erdos_151_R4
