import OMAReductions.R_arxiv_2609_06553_R1
import Mathlib

namespace OMA.R_arxiv_2609_06553_R1_H1_R1

open Matrix OMA.S_arxiv_2609_06553

private theorem recover {a b c d : ℝ} (hp : 0 < a + b)
    (hs : a + b = c + d) (hc : a^3 + b^3 = c^3 + d^3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have prod : a * b = c * d := by
    apply mul_left_cancel₀ (show 3 * (a + b) ≠ 0 by positivity)
    linear_combination (a+b)^2 * hs +
      ((a+b)*(c+d) + (c+d)^2 - 3*c*d) * hs - hc
  have root : (a - c) * (a - d) = 0 := by linear_combination a * hs - prod
  rcases mul_eq_zero.mp root with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Two rows have the same sum. The labelling puts them first. -/
def H1 : Prop :=
  ∀ K : FaceMatrix, (Kᵀ = K ∧ (∀ i, K i i = 1) ∧ (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) ∧
  (normalGram K).PosSemidef ∧ (normalGram K).rank = 3 ∧
  ∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0 ∧
    let u := fun i => ((K.mulVec S) i)⁻¹
    let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
    0 < T 0 0 ∧ (T 0 0 : ℝ) • normalGram K = T) → ∃ p : Equiv.Perm (Fin 4),
    (∑ j, K (p 0) j) = ∑ j, K (p 1) j

/-- Equal row sums persist under the entrywise cubic transformation. -/
def H2 : Prop :=
  ∀ K : FaceMatrix, (Kᵀ = K ∧ (∀ i, K i i = 1) ∧ (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) ∧
  (normalGram K).PosSemidef ∧ (normalGram K).rank = 3 ∧
  ∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0 ∧
    let u := fun i => ((K.mulVec S) i)⁻¹
    let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
    0 < T 0 0 ∧ (T 0 0 : ℝ) • normalGram K = T) → ∀ i j, (∑ k, K i k) = (∑ k, K j k) →
    (∑ k, normalGram K i k) = ∑ k, normalGram K j k

theorem main : H1 → H2 → OMA.R_arxiv_2609_06553_R1.H1 := by
  intro first cubic K hs hd ho hp hr S hS hk _ _ hT
  have hn : Kᵀ = K ∧ (∀ i, K i i = 1) ∧ (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) ∧
  (normalGram K).PosSemidef ∧ (normalGram K).rank = 3 ∧
  ∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0 ∧
    let u := fun i => ((K.mulVec S) i)⁻¹
    let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
    0 < T 0 0 ∧ (T 0 0 : ℝ) • normalGram K = T := ⟨hs, hd, ho, hp, hr, S, hS, hk, hT⟩
  obtain ⟨p, h⟩ := first K hn
  have g := cubic K hn _ _ h
  have row (M : FaceMatrix) (i : Fin 4) :
      (∑ j, M (p i) j) = ∑ j, M (p i) (p j) := (Equiv.sum_comp p _).symm
  let L := fun i j => K (p i) (p j)
  have sym (i j) : L j i = L i j := congrArg (fun M : FaceMatrix => M (p i) (p j)) hs
  have diag (i) : L i i = 1 := hd _
  rw [row K 0, row K 1] at h
  rw [row _ 0, row _ 1] at g
  simp only [Fin.sum_univ_four, normalGram, Matrix.of_apply, diag, ← show ∀ i j, L i j =
    K (p i) (p j) from fun _ _ => rfl, sym 0 1] at h g
  have pair := recover (a := L 0 2) (b := L 0 3) (c := L 1 2) (d := L 1 3)
    (add_pos (zero_lt_one.trans (ho _ _ (p.injective.ne (by decide : (0 : Fin 4) ≠ 2))).1)
      (zero_lt_one.trans (ho _ _ (p.injective.ne (by decide : (0 : Fin 4) ≠ 3))).1))
    (by linarith) (by linarith)
  suffices ∃ t : Equiv.Perm (Fin 4), t 0 = 1 ∧ ∀ i j, L (t i) (t j) = L i j by
    obtain ⟨t, ht, he⟩ := this
    refine ⟨p.symm.trans (t.trans p), fun bad => ?_, fun i j => ?_⟩
    · have e := congrArg (fun t : Equiv.Perm (Fin 4) => t (p 0)) bad
      simp [ht] at e
    · obtain ⟨i, rfl⟩ := p.surjective i
      obtain ⟨j, rfl⟩ := p.surjective j
      simpa [L, Equiv.trans_apply] using he i j
  rcases pair with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨Equiv.swap 0 1, by simp, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact (diag 1).trans (diag 0).symm
    · exact sym 0 1
    · exact a.symm
    · exact b.symm
    · exact (sym 0 1).symm
    · exact (diag 0).trans (diag 1).symm
    · exact a
    · exact b
    · exact (sym 1 2).trans (a.symm.trans (sym 0 2).symm)
    · exact (sym 0 2).trans (a.trans (sym 1 2).symm)
    · rfl
    · rfl
    · exact (sym 1 3).trans (b.symm.trans (sym 0 3).symm)
    · exact (sym 0 3).trans (b.trans (sym 1 3).symm)
    · rfl
    · rfl
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact (diag 1).trans (diag 0).symm
    · exact sym 0 1
    · exact a.symm
    · exact b.symm
    · exact (sym 0 1).symm
    · exact (diag 0).trans (diag 1).symm
    · exact b
    · exact a
    · exact (sym 1 3).trans (a.symm.trans (sym 0 2).symm)
    · exact (sym 0 3).trans (b.trans (sym 1 2).symm)
    · exact (diag 3).trans (diag 2).symm
    · exact sym 2 3
    · exact (sym 1 2).trans (b.symm.trans (sym 0 3).symm)
    · exact (sym 0 2).trans (a.trans (sym 1 3).symm)
    · exact (sym 2 3).symm
    · exact (diag 2).trans (diag 3).symm

end OMA.R_arxiv_2609_06553_R1_H1_R1
