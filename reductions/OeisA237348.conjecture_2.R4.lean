import FormalConjectures.OEIS.«237348»
import Mathlib

/-!
# Low-Shift vs High-Shift Parameter Split (OeisA237348.conjecture_2)

Partitions the ten shift parameters `d : Fin 10` (corresponding to `2*(d+1) ∈ {2, 4, ..., 20}`)
into small shifts (`d.val < 5`, i.e., `2..10`, `H1`) and larger shifts (`5 ≤ d.val`, i.e.,
`12..20`, `H2`).
-/

namespace OMA.R_OeisA237348_conjecture_2_R4

open OeisA237348

/-- Small shifts `d.val < 5` (`2*(d+1) ∈ {2, 4, 6, 8, 10}`). -/
def H1 : Prop :=
  ∀ (d : Fin 10) (n : ℕ), d.val < 5 →
    ![2, 11, 4, 15, 31, 4, 2, 77, 4, 7] d < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧
      (Nat.nth Nat.Prime (k - 1) + 2 * (d.val + 1)).Prime ∧
      (Nat.nth Nat.Prime (Nat.nth Nat.Prime (m - 1) - 1) + 2 * (d.val + 1)).Prime

/-- Larger shifts `5 ≤ d.val` (`2*(d+1) ∈ {12, 14, 16, 18, 20}`). -/
def H2 : Prop :=
  ∀ (d : Fin 10) (n : ℕ), 5 ≤ d.val →
    ![2, 11, 4, 15, 31, 4, 2, 77, 4, 7] d < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧
      (Nat.nth Nat.Prime (k - 1) + 2 * (d.val + 1)).Prime ∧
      (Nat.nth Nat.Prime (Nat.nth Nat.Prime (m - 1) - 1) + 2 * (d.val + 1)).Prime

theorem main : H1 → H2 → type_of% @OeisA237348.conjecture_2 := by
  intro h1 h2 d n hn
  by_cases hd : d.val < 5
  · exact h1 d n hd hn
  · exact h2 d n (by omega) hn

end OMA.R_OeisA237348_conjecture_2_R4
