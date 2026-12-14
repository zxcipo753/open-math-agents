import OMAReductions.R_arxiv_2407_06734_R1

namespace OMA.R_arxiv_2407_06734_R1_H1_R1

/-- Finite separation for a sum of row polytopes. A pure choice may
depend on the test direction, but the mixed choices work in every coordinate. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (T : Type) [Fintype T] [Nonempty T]
    (A : Fin n → Fin k → ℝ) (B : Fin n → T → Fin k → ℝ) (b : ℝ),
    (∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∃ s : Fin n → T,
      (∑ i, c i * ∑ j, (A j i - B j (s j) i)) ≤ b * ∑ i, c i) →
    ∃ w : Fin n → T → ℝ, (∀ j t, 0 ≤ w j t) ∧ (∀ j, ∑ t, w j t = 1) ∧
      ∀ i, (∑ j, (A j i - ∑ t, w j t * B j t i)) ≤ b

/-- Between successive distances to endpoints the average is affine
in the reciprocal radius. The first plateau and the tail are included. -/
def H2 : Prop :=
  let kernel (x r l h : ℝ) : ℝ := max 0 (min (x+r) h - max (x-r) l) / (2*r)
  let avg {k : ℕ} (l h : Fin k → ℚ) (c : Fin k → ℝ) (x : ℚ) (r : ℝ) : ℝ :=
    ∑ i, c i * kernel x r (l i) (h i)
  let radius {k : ℕ} (l h : Fin k → ℚ) (x : ℚ) (t : Option (Fin k × Bool)) : ℝ :=
    match t with
    | none => 1
    | some (i, b) =>
      let e : ℝ := if b then h i else l i
      if (x : ℝ) = e then 1 else |(x : ℝ) - e|
  ∀ (k : ℕ) (l h : Fin k → ℚ), (∀ i, l i ≤ h i) →
    ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∀ x : ℚ,
      ∃ t : (Option (Fin k × Bool)), ∀ r : ℝ, 0 < r → avg l h c x r ≤ avg l h c x (radius l h x t)

/-- Scalar variation bound for the envelope of a nonnegative step mixture. -/
def H3 : Prop :=
  let kernel (x r l h : ℝ) : ℝ := max 0 (min (x+r) h - max (x-r) l) / (2*r)
  let avg {k : ℕ} (l h : Fin k → ℚ) (c : Fin k → ℝ) (x : ℚ) (r : ℝ) : ℝ :=
    ∑ i, c i * kernel x r (l i) (h i)
  ∀ (k : ℕ) (l h : Fin k → ℚ), (∀ i, l i ≤ h i) →
    ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∀ M : ℚ → ℝ,
    (∀ x, IsGreatest {y | ∃ r : ℝ, 0 < r ∧ y = avg l h c x r} (M x)) →
    ∀ (n : ℕ) (u : ℕ → ℚ), Monotone u →
      (∑ j : Fin n, |M (u (j.val+1)) - M (u j)|) ≤ 2 * ∑ i, c i

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2407_06734_R1.H1 := by
  intro sep opt variation n u hu p v edge r hr k l h hl
  let kernel (x r l h : ℝ) : ℝ := max 0 (min (x+r) h - max (x-r) l) / (2*r)
  let avg {k : ℕ} (l h : Fin k → ℚ) (c : Fin k → ℝ) (x : ℚ) (r : ℝ) : ℝ :=
    ∑ i, c i * kernel x r (l i) (h i)
  let radius {k : ℕ} (l h : Fin k → ℚ) (x : ℚ) (t : Option (Fin k × Bool)) : ℝ :=
    match t with
    | none => 1
    | some (i, b) =>
      let e : ℝ := if b then h i else l i
      if (x : ℝ) = e then 1 else |(x : ℝ) - e|
  have radius_pos (x : ℚ) (q : Option (Fin k × Bool)) : 0 < radius l h x q := by
    match q with
    | none => exact one_pos
    | some (i,b) =>
      cases b <;> simp [radius] <;> split
      all_goals first | exact one_pos | exact abs_pos.mpr (sub_ne_zero.mpr (by norm_cast))
  let A := fun (j : Fin n) (i : Fin k) => kernel (p j) (r j) (l i) (h i)
  let B := fun (j : Fin n) (t : (Option (Fin k × Bool))) (i : Fin k) =>
    kernel (v j) (radius l h (v j) t) (l i) (h i)
  apply sep n k ((Option (Fin k × Bool))) A B 2
  intro c hc
  choose t ht using opt k l h hl c hc
  let M := fun x => avg l h c x (radius l h x (t x))
  have hm : ∀ x, IsGreatest {y | ∃ s : ℝ, 0 < s ∧ y = avg l h c x s} (M x) := by
    intro x
    refine ⟨⟨_, radius_pos x (t x), rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ht x s hs
  refine ⟨fun j => t (v j), ?_⟩
  calc
    _ = ∑ j, (avg l h c (p j) (r j) - M (v j)) := by
      simp only [Finset.mul_sum, mul_sub]
      rw [Finset.sum_comm]
      simp only [Finset.sum_sub_distrib, avg, M, A, B]
    _ ≤ ∑ j : Fin n, |M (u (j.val+1)) - M (u j)| := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply (sub_le_sub_right (ht (p j) (r j) (by exact_mod_cast hr j)) (M (v j))).trans
      change M (p j) - M (v j) ≤ _
      rcases edge j with ⟨hp,hv⟩ | ⟨hp,hv⟩ <;> rw [hp,hv]
      · rw [abs_sub_comm]
        exact le_abs_self _
      · exact le_abs_self _
    _ ≤ _ := variation k l h hl c hc M hm n u hu

end OMA.R_arxiv_2407_06734_R1_H1_R1
