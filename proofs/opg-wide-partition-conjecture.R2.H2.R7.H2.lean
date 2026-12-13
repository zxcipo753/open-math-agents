import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R7
import Mathlib

/-!
# `opg-wide-partition-conjecture.R2.H2.R7.H2`

The hypotheses of `H2` are never satisfied together. Parts are positive, so a part below `a ≤ 2`
forces `a = 2` and the part `1` to be present. Then `{2, 2, 1}` is a subpartition. Its conjugate
is `(3, 2)`, and its first part `3` exceeds the largest part `2`, so dominance fails at `k = 1`
and the partition is not wide.
-/

namespace OMA.WidePartitionR2H2R7H2

open OMA.S_opg_wide_partition_conjecture

/-- The subpartition `{2, 2, 1}` does not dominate its conjugate. -/
private lemma not_dom_221 :
    ¬ Dominates (sortedParts ({2, 2, 1} : Multiset ℕ)) (conjugate ({2, 2, 1} : Multiset ℕ)) := by
  intro h
  have h1 := h 1
  have hsup : ({2, 2, 1} : Multiset ℕ).sup = 2 := by decide
  have hconj : ((conjugate ({2, 2, 1} : Multiset ℕ)).take 1).sum = 3 := by
    rw [conjugate, hsup]
    decide
  have hsort : ((sortedParts ({2, 2, 1} : Multiset ℕ)).take 1).sum ≤ 2 := by
    rcases hs : sortedParts ({2, 2, 1} : Multiset ℕ) with _ | ⟨x, t⟩
    · simp
    · have hx : x ∈ ({2, 2, 1} : Multiset ℕ) := by
        have hx' : x ∈ sortedParts ({2, 2, 1} : Multiset ℕ) := by rw [hs]; simp
        rwa [sortedParts, Multiset.mem_sort] at hx'
      have hx2 : x ≤ 2 := by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        omega
      simpa using hx2
  omega

/-- `{2, 2, 1}` sits inside any multiset containing `2` twice and `1` at least once. -/
private lemma le_221 {m : Multiset ℕ} (h2 : m.count 2 = 2) (h1 : 1 ∈ m) :
    ({2, 2, 1} : Multiset ℕ) ≤ m := by
  rw [Multiset.le_iff_count]
  intro x
  have h1' : 1 ≤ m.count 1 := Multiset.one_le_count_iff_mem.mpr h1
  by_cases hx2 : x = 2
  · subst hx2
    simp [h2]
  · by_cases hx1 : x = 1
    · subst hx1
      simpa using h1'
    · simp [hx1, hx2]

end OMA.WidePartitionR2H2R7H2

open OMA.S_opg_wide_partition_conjecture in
theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R7.H2 := by
  intro n lam a ha2 hcount _ hsmall hw
  exfalso
  obtain ⟨b, hb, hba⟩ := hsmall
  have hbpos : 0 < b := lam.parts_pos hb
  have ha : a = 2 := by omega
  have hb1 : b = 1 := by omega
  subst ha hb1
  exact OMA.WidePartitionR2H2R7H2.not_dom_221 (hw _ (OMA.WidePartitionR2H2R7H2.le_221 hcount hb))
