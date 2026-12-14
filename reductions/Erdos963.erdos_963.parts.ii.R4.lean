import FormalConjectures.ErdosProblems.«963»

/-!
# Unconditional `n = 1` Base Case and Parity Split (`2 ≤ n`) for Erdős Problem 963(ii) (`R4`)

Unconditionally proves `Erdos963.erdos_963.parts.ii` at `n = 1` (`Nat.log 2 1 = 0 ≤ f 1`) and
splits `2 ≤ n` into even (`H1`) and odd (`H2`) integers `n`.
-/

namespace OMA.R_Erdos963_erdos_963_parts_ii_R4

open Erdos963

/-- Even integers `2 ≤ n` in Erdős Problem 963(ii). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → Nat.log 2 n ≤ f n

/-- Odd integers `2 ≤ n` in Erdős Problem 963(ii). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → Nat.log 2 n ≤ f n

theorem main : H1 → H2 → type_of% @Erdos963.erdos_963.parts.ii := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1
    simp
  · have hn2 : 2 ≤ n := by omega
    rcases Nat.even_or_odd n with hev | hodd
    · exact h1 n hn2 hev
    · exact h2 n hn2 hodd

end OMA.R_Erdos963_erdos_963_parts_ii_R4
