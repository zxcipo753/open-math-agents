import FormalConjectures.OEIS.«115366»
import Mathlib

/-!
# Limit Existence and Numerical Interval Localization Split (OeisA115366.conjecture)

Decouples the existence of a limiting ratio `L` for `a n / π(10^n)` (`H1`) from the
asymptotic numerical bounds `1.77 ≤ L ≤ 1.78` (`H2`).
-/

namespace OMA.R_OeisA115366_conjecture_R3

open Filter OeisA115366

/-- Existence of a real limit `L` of `a n / Nat.primeCounting' (10 ^ n)`. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) atTop (nhds L)

/-- Any limit `L` of `a n / Nat.primeCounting' (10 ^ n)` satisfies `1.77 ≤ L ≤ 1.78`. -/
def H2 : Prop :=
  ∀ L : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) atTop (nhds L) →
    1.77 ≤ L ∧ L ≤ 1.78

theorem main : H1 → H2 → type_of% @OeisA115366.conjecture := by
  intro h1 h2
  rcases h1 with ⟨L, hL⟩
  rcases h2 L hL with ⟨hlo, hhi⟩
  exact ⟨L, hL, hlo, hhi⟩

end OMA.R_OeisA115366_conjecture_R3
