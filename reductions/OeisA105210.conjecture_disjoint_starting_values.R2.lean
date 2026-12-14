import FormalConjectures.OEIS.«105210»
import Mathlib

/-!
# Symmetry Reduction and Ordered-Pair Split for Disjoint Orbits (OeisA105210.conjecture_disjoint_starting_values)

Uses commutativity of set intersection (`Set.inter_comm`) to reduce all distinct starting
pairs `(j, k)` from `{1, 393, 412, 668, 932}` to strictly ordered pairs `j < k`, splitting
into pairs involving `1` (`H1`) and pairs among `{393, 412, 668, 932}` (`H2`).
-/

namespace OMA.R_OeisA105210_conjecture_disjoint_starting_values_R2

open OeisA105210

/-- Disjointness of `sequenceSet 1` from `sequenceSet k` for `k ∈ {393, 412, 668, 932}`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ∈ ({393, 412, 668, 932} : Set ℕ) → sequenceSet 1 ∩ sequenceSet k = ∅

/-- Pairwise disjointness for ordered pairs `j < k` in `{393, 412, 668, 932}`. -/
def H2 : Prop :=
  ∀ j k : ℕ, j ∈ ({393, 412, 668, 932} : Set ℕ) →
    k ∈ ({393, 412, 668, 932} : Set ℕ) → j < k → sequenceSet j ∩ sequenceSet k = ∅

theorem main : H1 → H2 → type_of% @OeisA105210.conjecture_disjoint_starting_values := by
  intro h1 h2 j k hj hk hne
  have hord : ∀ a b : ℕ, a ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
      b ∈ ({1, 393, 412, 668, 932} : Set ℕ) → a < b → sequenceSet a ∩ sequenceSet b = ∅ := by
    intro a b ha hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · omega
      · exact h1 b (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hb')
    · rcases hb with rfl | hb'
      · omega
      · exact h2 a b (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using ha')
          (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hb') hab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord j k hj hk hlt
  · rw [Set.inter_comm]
    exact hord k j hk hj hgt

end OMA.R_OeisA105210_conjecture_disjoint_starting_values_R2
