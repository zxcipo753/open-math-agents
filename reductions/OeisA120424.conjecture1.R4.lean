import FormalConjectures.OEIS.«120424»
import Mathlib

/-!
# Two-Sided Asymptotic Density Bound Split (OeisA120424.conjecture1)

Splits the convergence of the even-term density of `OeisA120424.a` toward `1/2` into
the asymptotic lower bound (`H1`) and asymptotic upper bound (`H2`).
-/

namespace OMA.R_OeisA120424_conjecture1_R4

open Filter OeisA120424

/-- Asymptotic lower bound: eventually `1/2 - ε < evenDensity n`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1 / 2 : ℝ) - ε <
      ((Finset.filter (fun k => a k % 2 = 0) (Finset.range n)).card : ℝ) / (n : ℝ)

/-- Asymptotic upper bound: eventually `evenDensity n < 1/2 + ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((Finset.filter (fun k => a k % 2 = 0) (Finset.range n)).card : ℝ) / (n : ℝ) <
      (1 / 2 : ℝ) + ε

theorem main : H1 → H2 → type_of% @OeisA120424.conjecture1 := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hboth := (h1 ε hε).and (h2 ε hε)
  rw [Filter.eventually_atTop] at hboth
  rcases hboth with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hlo, hhi⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end OMA.R_OeisA120424_conjecture1_R4
