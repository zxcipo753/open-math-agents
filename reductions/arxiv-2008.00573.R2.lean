import OMAStatements.S_arxiv_2008_00573
import Mathlib

/-!
# Euler-Boundary vs Higher-Genus Split for Non-Orientable Maps (arxiv-2008.00573)

Deduces `2 ≤ e` from `0 < n`, `0 < m`, and `n + m ≤ e`, and separates realizability of
prescribed vertex/face degree sequences on non-orientable surfaces into the extremal
Euler-characteristic boundary (`n + m = e`) and the strict higher-genus interior (`n + m < e`).
-/

namespace OMA.R_arxiv_2008_00573_R2

open OMA.S_arxiv_2008_00573

/-- Extremal Euler-characteristic boundary `n + m = e` (with `2 ≤ e`). -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 2 ≤ e → 0 < n → 0 < m → n + m = e →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e →
        ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M

/-- Strict higher-genus interior `n + m < e` (with `3 ≤ e`). -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 3 ≤ e → 0 < n → 0 < m → n + m < e →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e →
        ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00573.main := by
  intro h1 h2 e n m hn hm d t hd ht hsd hst hnm
  rcases eq_or_lt_of_le hnm with heq | hlt
  · exact h1 e n m (by omega) hn hm heq d t hd ht hsd hst
  · exact h2 e n m (by omega) hn hm hlt d t hd ht hsd hst

end OMA.R_arxiv_2008_00573_R2
