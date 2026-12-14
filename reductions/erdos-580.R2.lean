import OMAStatements.S_erdos_580
import Mathlib

namespace OMA.R_erdos_580_R2

open OMA.S_erdos_580

/-- Even-order Loebl–Komlós–Sós `(n/2, n/2, n/2)` case (`n = 2k`): if at least `k` vertices
of a graph on `2k` vertices have degree at least `k`, then `G` contains every tree on at most
`k` vertices. -/
def H1 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin (2 * k))),
    k ≤ numHighDegree G →
    ∀ (m : ℕ), m ≤ k →
    ∀ (T : SimpleGraph (Fin m)), T.IsTree → T.IsContained G

/-- Odd-order Loebl–Komlós–Sós `(n/2, n/2, n/2)` case (`n = 2k + 1`): if at least `k + 1`
vertices of a graph on `2k + 1` vertices have degree at least `k + 1`, then `G` contains every
tree on at most `k` vertices. -/
def H2 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin (2 * k + 1))),
    k + 1 ≤ numHighDegree G →
    ∀ (m : ℕ), m ≤ k →
    ∀ (T : SimpleGraph (Fin m)), T.IsTree → T.IsContained G

theorem main : H1 → H2 → type_of% @OMA.S_erdos_580.main := by
  intro h1 h2 n G hdeg m hm T hT
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdeg' : k ≤ numHighDegree G := by
      have : (k : ℚ) ≤ (numHighDegree G : ℚ) := by
        push_cast at hdeg
        linarith
      exact_mod_cast this
    have hm' : m ≤ k := by
      have : (m : ℚ) ≤ (k : ℚ) := by
        push_cast at hm
        linarith
      exact_mod_cast this
    exact h1 k G hdeg' m hm' T hT
  · have hdeg' : k + 1 ≤ numHighDegree G := by
      by_contra hlt
      push Not at hlt
      have hle : (numHighDegree G : ℚ) ≤ (k : ℚ) := by
        exact_mod_cast Nat.le_of_lt_succ hlt
      push_cast at hdeg
      linarith
    have hm' : m ≤ k := by
      by_contra hlt
      push Not at hlt
      have hge : ((k + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by
        exact_mod_cast hlt
      push_cast at hm hge
      linarith
    exact h2 k G hdeg' m hm' T hT

end OMA.R_erdos_580_R2
