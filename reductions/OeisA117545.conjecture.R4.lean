import FormalConjectures.OEIS.«117545»
import Mathlib

/-!
# Unit-Base Discharge and Parity Split for Cyclotomic Primes (OeisA117545.conjecture)

Unconditionally discharges `n = 1` via `k = 2` (since `|Φ_2(1)| = 2` is prime), and
separates `n ≥ 2` into even bases (`H1`) and odd bases (`H2`).
-/

namespace OMA.R_OeisA117545_conjecture_R4

open OeisA117545

/-- Even bases `2 ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ k > 0, ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

/-- Odd bases `3 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∃ k > 0, ((Polynomial.cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime

theorem main : H1 → H2 → type_of% @OeisA117545.conjecture := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨2, by decide, ?_⟩
    rw [Polynomial.cyclotomic_two]
    norm_num
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n (by omega) he
    · have hn3 : 3 ≤ n := by rcases ho with ⟨m, rfl⟩; omega
      exact h2 n hn3 ho

end OMA.R_OeisA117545_conjecture_R4
