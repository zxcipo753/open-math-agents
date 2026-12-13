import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R1

/-!
A nontrivial multiplicative relation on four exponentials produces a
nonzero integral multiple of the basic period. Exchange one logarithm
for that period, keeping the other three logarithms and their exponentials
inside the original field.
-/

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R1_H3_R1

open Complex IntermediateField

/-- Three logarithms independent modulo the period, with the period adjoined. -/
def H1 : Prop :=
  ∀ w : Fin 3 → ℂ, LinearIndependent ℚ (Fin.cons (2 * Real.pi * I) w : Fin 4 → ℂ) →
    ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (adjoin ℚ (insert (2 * Real.pi * I) (Set.range w ∪ Set.range (exp ∘ w))))

/-- Four logarithms of multiplicatively independent numbers. -/
def H2 : Prop :=
  ∀ z : Fin 4 → ℂ,
    (∀ a : Fin 4 → ℤ, (∏ i, exp (z i) ^ a i) = 1 → ∀ i, a i = 0) →
    ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ
      (adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)))

private lemma exchange {z : Fin 4 → ℂ} (hz : LinearIndependent ℚ z)
    (a : Fin 4 → ℤ) (j : Fin 4) (hj : a j ≠ 0)
    (ha : (∏ i, exp (z i) ^ a i) = 1) :
    let τ : ℂ := 2 * Real.pi * I
    τ ∈ adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)) ∧
      LinearIndependent ℚ (Fin.cons τ (z ∘ j.succAbove) : Fin 4 → ℂ) := by
  intro τ
  let F := adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))
  have h : exp (∑ i, (a i : ℚ) • z i) = 1 := by
    simp only [exp_sum, Rat.smul_def, Rat.cast_intCast, exp_int_mul, ha]
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h
  have rel : ∑ i, (a i : ℚ) • z i = (k : ℚ) • τ := by
    simpa only [τ, Rat.smul_def, Rat.cast_intCast] using hk
  have hj' : (a j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hk' : (k : ℚ) ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at rel
    exact hj' (Fintype.linearIndependent_iff.mp hz (fun i => (a i : ℚ)) rel j)
  constructor
  · change τ ∈ F
    have hmem : ∑ i, (a i : ℚ) • z i ∈ F := by
      apply sum_mem
      intro i _
      exact F.toSubalgebra.smul_mem (subset_adjoin ℚ _ (Or.inl (Set.mem_range_self i))) _
    rw [rel] at hmem
    exact (F.toSubalgebra.toSubmodule.smul_mem_iff hk').mp hmem
  · rw [linearIndependent_finCons]
    refine ⟨hz.comp _ Fin.succAbove_right_injective, ?_⟩
    rw [Set.range_comp, Fin.range_succAbove]
    intro ht
    let U := Submodule.span ℚ (z '' {j}ᶜ)
    have hrest : ∑ i ∈ Finset.univ.erase j, (a i : ℚ) • z i ∈ U := by
      refine U.sum_mem fun i hi => U.smul_mem _ (Submodule.subset_span ?_)
      exact ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩
    have hsum : ∑ i, (a i : ℚ) • z i ∈ U := rel.symm ▸ U.smul_mem _ ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
    have hlead := U.sub_mem hsum hrest
    rw [add_sub_cancel_right] at hlead
    exact hz.notMem_span j ((U.smul_mem_iff hj').mp hlead)

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R1.H3 := by
  intro period free z hz
  by_cases h : ∀ a : Fin 4 → ℤ, (∏ i, exp (z i) ^ a i) = 1 → ∀ i, a i = 0
  · exact free z h
  push Not at h
  obtain ⟨a, ha, j, hj⟩ := h
  obtain ⟨ht, hw⟩ := exchange hz a j hj ha
  let w := z ∘ j.succAbove
  have inc : adjoin ℚ (insert (2 * Real.pi * I) (Set.range w ∪ Set.range (exp ∘ w))) ≤
      adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)) := by
    rw [adjoin_le_iff]
    refine Set.insert_subset ht ?_
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact subset_adjoin ℚ _ (Or.inl ⟨j.succAbove i, rfl⟩)
    · exact subset_adjoin ℚ _ (Or.inr ⟨j.succAbove i, rfl⟩)
  exact (period w hw).trans (trdeg_le_of_injective (inclusion inc) (inclusion_injective inc))

end OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R1_H3_R1
