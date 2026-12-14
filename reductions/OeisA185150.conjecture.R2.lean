import FormalConjectures.OEIS.«185150»


/-!
Reduction R2 for `OeisA185150.conjecture`.
-/

namespace OMA.R_OeisA185150_conjecture_R2

open OeisA185150

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 2 = 0 → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 2 = 1 → 0 < a n

theorem main : H1 → H2 → type_of% @OeisA185150.conjecture := by
  intro hev hodd n hn
  by_cases hp : n % 2 = 0
  · exact hev n hn hp
  · exact hodd n hn (by omega)

end OMA.R_OeisA185150_conjecture_R2
