import OMAReductions.R_arxiv_2609_06717_R1

/-!
Index gaps by the number r of letters to their right. Inserting a maximum
creates r inversions, and is legal exactly when the prefix avoids 132.
For a long prefix, compare active-gap counts one gap at a time.
For a short prefix, pool the counts and include the extra gap at the
front of the longer words.
-/

namespace OMA.R_arxiv_2609_06717_R1_H2_R1

open Finset OMA.S_arxiv_2609_06717
open scoped Classical

/-- Delete the maximum and sort the resulting words by its former gap. -/
def H1 : Prop :=
  ∀ n k : ℕ, n ≤ k →
  let B (m r t : ℕ) := (univ.filter fun w : Equiv.Perm (Fin m) =>
    Avoids1324 w ∧ inversions w = t ∧
    ¬ ∃ a b c : Fin m, a < b ∧ b < c ∧ c.val < m-r ∧ w a < w c ∧ w c < w b).card
  avoidanceCount (n+1) k = ∑ r ∈ range (n+1), B n r (k-r)

/-- Counts with a fixed short suffix and a restricted prefix grow with length. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2*(n+1)+6 < k →
  let B (m r t : ℕ) := (univ.filter fun w : Equiv.Perm (Fin m) =>
    Avoids1324 w ∧ inversions w = t ∧
    ¬ ∃ a b c : Fin m, a < b ∧ b < c ∧ c.val < m-r ∧ w a < w c ∧ w c < w b).card
  ∀ r : ℕ, 2*r ≤ n → B n r (k-r) ≤ B (n+1) r (k-r)

/-- The long suffixes satisfy an aggregate diagonal bound. -/
def H3 : Prop :=
  ∀ n k : ℕ, 2*(n+1)+6 < k →
  let B (m r t : ℕ) := (univ.filter fun w : Equiv.Perm (Fin m) =>
    Avoids1324 w ∧ inversions w = t ∧
    ¬ ∃ a b c : Fin m, a < b ∧ b < c ∧ c.val < m-r ∧ w a < w c ∧ w c < w b).card
  (∑ r ∈ (range (n+1)).filter (fun r => ¬ 2*r ≤ n), B n r (k-r)) ≤
    ∑ r ∈ (range (n+2)).filter (fun r => ¬ 2*r ≤ n), B (n+1) r (k-r)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2609_06717_R1.H2 := by
  intro deletion short long m k hm hk
  apply (OMA.R_arxiv_2609_06717_R1.residual_iff m k).mp
  obtain _ | n := m
  · omega
  let B (m r t : ℕ) := (univ.filter fun w : Equiv.Perm (Fin m) =>
    Avoids1324 w ∧ inversions w = t ∧
    ¬ ∃ a b c : Fin m, a < b ∧ b < c ∧ c.val < m-r ∧ w a < w c ∧ w c < w b).card
  have split (a : ℕ) (ha : a ≤ k) :
      avoidanceCount (a+1) k =
        (∑ r ∈ (range (a+1)).filter (fun r => 2*r ≤ n), B a r (k-r)) +
        ∑ r ∈ (range (a+1)).filter (fun r => ¬ 2*r ≤ n), B a r (k-r) := by
    rw [sum_filter_add_sum_filter_not]
    exact deletion a k ha
  rw [split n (by omega), split (n+1) (by omega)]
  refine Nat.add_le_add ?_ (long n k hk)
  have same : (range (n+2)).filter (fun r => 2*r ≤ n) =
      (range (n+1)).filter (fun r => 2*r ≤ n) := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [same]
  exact sum_le_sum fun r hr => short n k hk r (mem_filter.mp hr).2

end OMA.R_arxiv_2609_06717_R1_H2_R1
