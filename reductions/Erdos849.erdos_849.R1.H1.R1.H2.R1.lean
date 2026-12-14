import OMAReductions.R_Erdos849_erdos_849_R1_H1_R1
import Mathlib

/-! Cover a family of rows by the fibres of a two-row intersection and its exceptions. -/

namespace OMA.R_Erdos849_erdos_849_R1_H1_R1_H2_R1

private def row (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).image n.choose

private def exceptional (s : Finset ℕ) (m n : ℕ) : Finset ℕ :=
  s.filter fun r => Disjoint (row r) (row m ∩ row n)

/-- Uniform bound on the number of distinct coefficients common to two
different rows, ignoring the unit entries. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ m n : ℕ, m ≠ n → (row m ∩ row n).card ≤ C

/-- In every nontrivial pairwise intersecting family there are two rows
whose common coefficients meet all but a bounded number of rows. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ s : Finset ℕ, 1 < s.card →
    (s : Set ℕ).Pairwise (fun i j => (row i ∩ row j).Nonempty) →
    ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ (exceptional s m n).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1_H1_R1.H2 := by
  classical
  rintro ⟨C, overlap⟩ ⟨D, pick⟩ t ht
  refine ⟨1 + D + C * (t - 1), ?_⟩
  intro N cap s sub pairs
  by_cases hs : 1 < s.card
  · obtain ⟨m, _, n, _, ne, few⟩ := pick s hs pairs
    let A := row m ∩ row n
    let W := fun a => (Finset.range N).filter (fun r => a ∈ row r)
    have cover : s ⊆ exceptional s m n ∪ A.biUnion W := by
      intro r hr
      apply Finset.mem_union.mpr
      by_cases hd : Disjoint (row r) A
      · exact Or.inl (Finset.mem_filter.mpr ⟨hr, hd⟩)
      obtain ⟨a, ha, ha'⟩ := Finset.not_disjoint_iff.mp hd
      exact Or.inr (Finset.mem_biUnion.mpr ⟨a, ha', Finset.mem_filter.mpr ⟨sub hr, ha⟩⟩)
    have bound : (A.biUnion W).card ≤ C * (t - 1) := by
      calc
        _ ≤ ∑ a ∈ A, (W a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, (t - 1) :=
          Finset.sum_le_sum (fun a _ => Nat.le_sub_one_of_lt (cap a))
        _ = A.card * (t - 1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (overlap m n ne)
    have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    omega
  · omega

end OMA.R_Erdos849_erdos_849_R1_H1_R1_H2_R1
