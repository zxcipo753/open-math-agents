import OMAStatements.S_mo_21520

/-!
# Reduce mo-21520 by separating pairwise t-intersecting families (r = 2) from r-wise intersecting families (r ≥ 3)

Splits Frankl's multi-intersection extremal bound for `k`-uniform `r`-wise `t`-intersecting
families into the pairwise case `r = 2` (`H1`) and higher-arity intersections `r ≥ 3` (`H2`).
-/

namespace OMA.R_mo_21520_R2

open OMA.S_mo_21520

/-- Pairwise `t`-intersecting case `r = 2` of Frankl's extremal bound. -/
def H1 : Prop :=
  ∀ (n k t : ℕ), 1 ≤ t → t ≤ k → k ≤ n →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → multiInter 2 t F →
    ∃ i : ℕ, t + 2 * i ≤ n ∧ F.card ≤ (frankl n k 2 t i).card

/-- Multi-wise `t`-intersecting case `r ≥ 3` of Frankl's extremal bound. -/
def H2 : Prop :=
  ∀ (n k r t : ℕ), 3 ≤ r → 1 ≤ t → t ≤ k → k ≤ n →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → multiInter r t F →
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n k r t i).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_21520.main := by
  intro h1 h2 n k r t hr ht htk hkn F hcard hinter
  by_cases hr2 : r = 2
  · subst hr2
    exact h1 n k t ht htk hkn F hcard hinter
  · exact h2 n k r t (by omega) ht htk hkn F hcard hinter

end OMA.R_mo_21520_R2
