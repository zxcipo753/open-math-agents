import FormalConjectures.OEIS.«153330»
import Mathlib

/-!
# Two-Sided Asymptotic Ratio Bound Split (OeisA153330.conjecture4)

Splits the convergence of the signed occurrence ratio for `OeisA153330.a` toward `1`
into the asymptotic lower bound (`H1`) and asymptotic upper bound (`H2`).
-/

namespace OMA.R_OeisA153330_conjecture4_R4

open Filter OeisA153330

/-- Asymptotic lower bound: eventually `1 - ε < count(m) / count(-m)`. -/
def H1 : Prop :=
  ∀ (m : ℤ), m.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) → (∃ n, 0 < n ∧ a n = some m) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - ε < (((Finset.Icc 1 n).filter (fun i => a i = some m)).card : ℝ) /
        (((Finset.Icc 1 n).filter (fun i => a i = some (-m))).card : ℝ)

/-- Asymptotic upper bound: eventually `count(m) / count(-m) < 1 + ε`. -/
def H2 : Prop :=
  ∀ (m : ℤ), m.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) → (∃ n, 0 < n ∧ a n = some m) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (((Finset.Icc 1 n).filter (fun i => a i = some m)).card : ℝ) /
        (((Finset.Icc 1 n).filter (fun i => a i = some (-m))).card : ℝ) < 1 + ε

theorem main : H1 → H2 → type_of% @OeisA153330.conjecture4 := by
  intro h1 h2 m hm hocc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hboth := (h1 m hm hocc ε hε).and (h2 m hm hocc ε hε)
  rw [Filter.eventually_atTop] at hboth
  rcases hboth with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hlo, hhi⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end OMA.R_OeisA153330_conjecture4_R4
