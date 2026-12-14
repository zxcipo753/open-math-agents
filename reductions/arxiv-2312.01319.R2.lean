import OMAStatements.S_arxiv_2312_01319

namespace OMA.R_arxiv_2312_01319_R2

open OMA.S_arxiv_2312_01319

/-- Erdos similarity conjecture for compact (closed and bounded) infinite subsets of R. -/
def H1 : Prop :=
  ∀ A : Set ℝ, A.Infinite → Bornology.IsBounded A → IsClosed A →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E

/-- Erdos similarity conjecture for non-closed bounded infinite subsets of R. -/
def H2 : Prop :=
  ∀ A : Set ℝ, A.Infinite → Bornology.IsBounded A → ¬ IsClosed A →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2312_01319.main := by
  intro h1 h2 A hinf
  by_cases hbd : Bornology.IsBounded A
  · by_cases hcl : IsClosed A
    · exact h1 A hinf hbd hcl
    · exact h2 A hinf hbd hcl
  · refine ⟨Set.Icc (0 : ℝ) 1, measurableSet_Icc, ?_, ?_⟩
    · rw [Real.volume_Icc]
      norm_num
    · intro c d hd hsub
      apply hbd
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨(1 + |c|) / |d|, fun x hx => ?_⟩
      have hmem : c + d * x ∈ Set.Icc (0 : ℝ) 1 := hsub ⟨x, hx, rfl⟩
      have hcd : |c + d * x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hmem.1, hmem.2]
      have hdx : |d * x| ≤ 1 + |c| := by
        have htri := abs_sub (c + d * x) c
        have heq : (c + d * x) - c = d * x := by ring
        rw [heq] at htri
        linarith
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      rw [abs_mul] at hdx
      exact (le_div_iff₀ (abs_pos.mpr hd)).mpr (by linarith)

end OMA.R_arxiv_2312_01319_R2
