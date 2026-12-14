import OMAReductions.R_arxiv_1807_04860_R1

/-! Discretize at the inverse square of the logarithmic frequency.
Only a sum of single-cell error probabilities is required. -/

namespace OMA.R_arxiv_1807_04860_R1_H2_R1

open MeasureTheory ProbabilityTheory OMA.S_arxiv_1807_04860
open scoped ENNReal

/-- A local increment estimate summed over the cells. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (g : Bool × ℕ → Ω → ℝ), iIndepFun g (volume : Measure Ω) →
    (∀ i, HasLaw (g i) (gaussianReal 0 1) (volume : Measure Ω)) →
  let fieldAt := fun (T : ℝ) (ω : Ω) (h : ℝ) =>
    ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      (g (false,p) ω * Real.cos (h * Real.log p) +
        g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))
  let mesh : ℝ → ℕ := fun (T : ℝ) => ⌊Real.log T⌋₊ ^ 2 + 1
  let jump := fun (T : ℝ) (i : ℕ) =>
    {ω | ∃ h : ℝ, (i : ℝ) ≤ h * mesh T ∧ h * mesh T < i + 1 ∧
      fieldAt T ω ((i : ℝ) / mesh T) + 1 < fieldAt T ω h}
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ L : ℝ, ∀ T ≥ L,
      ∑ i ∈ Finset.range (mesh T + 1), volume (jump T i) ≤ δ

/-- The upper tail on the finite grid alone. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (g : Bool × ℕ → Ω → ℝ), iIndepFun g (volume : Measure Ω) →
    (∀ i, HasLaw (g i) (gaussianReal 0 1) (volume : Measure Ω)) →
  let fieldAt := fun (T : ℝ) (ω : Ω) (h : ℝ) =>
    ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      (g (false,p) ω * Real.cos (h * Real.log p) +
        g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))
  let mesh : ℝ → ℕ := fun (T : ℝ) => ⌊Real.log T⌋₊ ^ 2 + 1
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ K L : ℝ, ∀ T ≥ L,
      volume {ω | ∃ i : ℕ, i ≤ mesh T ∧ m T + K < fieldAt T ω ((i : ℝ) / mesh T)} ≤ δ

theorem main : H1 → H2 → OMA.R_arxiv_1807_04860_R1.H2 := by
  intro localBound grid Ω _ _ g hi hl
  let fieldAt := fun (T : ℝ) (ω : Ω) (h : ℝ) =>
    ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      (g (false,p) ω * Real.cos (h * Real.log p) +
        g (true,p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))
  let mesh : ℝ → ℕ := fun (T : ℝ) => ⌊Real.log T⌋₊ ^ 2 + 1
  let jump := fun (T : ℝ) (i : ℕ) =>
    {ω | ∃ h : ℝ, (i : ℝ) ≤ h * mesh T ∧ h * mesh T < i + 1 ∧
      fieldAt T ω ((i : ℝ) / mesh T) + 1 < fieldAt T ω h}
  dsimp only
  intro ε hε
  have pos := ENNReal.half_pos hε.ne'
  obtain ⟨A, ha⟩ := localBound Ω g hi hl _ pos
  obtain ⟨K, B, hb⟩ := grid Ω g hi hl _ pos
  refine ⟨K + 1, max A B, ?_⟩
  intro T ht
  let S := Finset.range (mesh T + 1)
  let E := {ω | ∃ i : ℕ, i ≤ mesh T ∧ m T + K < fieldAt T ω ((i : ℝ) / mesh T)}
  have err : volume (⋃ i ∈ S, jump T i) ≤ ε / 2 :=
    (measure_biUnion_finset_le S _).trans (ha T (le_max_left _ _ |>.trans ht))
  refine le_trans (measure_mono (t := E ∪ ⋃ i ∈ S, jump T i) ?_)
    ((measure_union_le _ _).trans ((add_le_add (hb T (le_max_right _ _ |>.trans ht)) err).trans
      (le_of_eq (ENNReal.add_halves ε))))
  intro ω hω
  by_contra hout
  change K + 1 < sSup (fieldAt T ω '' Set.Icc (0 : ℝ) 1) - m T at hω
  apply hω.not_ge
  apply sub_le_iff_le_add.mpr
  apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨h, ⟨h0, h1⟩, rfl⟩
  let i := ⌊h * mesh T⌋₊
  have lo : (i : ℝ) ≤ h * mesh T := Nat.floor_le (by positivity)
  have top : h * mesh T ≤ (mesh T : ℝ) := mul_le_of_le_one_left (by positivity) h1
  have hi' : i ≤ mesh T := by exact_mod_cast lo.trans top
  have point : fieldAt T ω ((i : ℝ) / mesh T) ≤ m T + K :=
    le_of_not_gt fun bad => hout (Or.inl ⟨i, hi', bad⟩)
  have osc : fieldAt T ω h ≤ fieldAt T ω ((i : ℝ) / mesh T) + 1 := by
    apply le_of_not_gt
    intro bad
    exact hout (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))
      (show ω ∈ jump T i from ⟨h, lo, Nat.lt_floor_add_one _, bad⟩)))
  linarith

end OMA.R_arxiv_1807_04860_R1_H2_R1
