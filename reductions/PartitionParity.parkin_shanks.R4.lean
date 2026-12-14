import FormalConjectures.Paper.PartitionParity

/-!
# Complement-Density Reduction and Liminf-Limsup Split of Parkin-Shanks

Unconditionally proves that `partialDensity` of `{n | Even (partitionNumber n)}` lies in
`[0, 1]` and sums with `partialDensity` of `{n | Odd (partitionNumber n)}` to `1` for all
`b ≥ 1`, reducing both halves of Parkin-Shanks to `1 / 2 ≤ liminf` and `limsup ≤ 1 / 2`
for the even-partition density alone.
-/

namespace OMA.R_PartitionParity_parkin_shanks_R4

open Nat Filter Set
open scoped Topology

/-- Lower asymptotic density bound `1 / 2 ≤ liminf` for even partition numbers. -/
def H1 : Prop :=
  (1 / 2 : ℝ) ≤ liminf
    (fun b : ℕ => {n : ℕ | Even (partitionNumber n)}.partialDensity Set.univ b) atTop

/-- Upper asymptotic density bound `limsup ≤ 1 / 2` for even partition numbers. -/
def H2 : Prop :=
  limsup
    (fun b : ℕ => {n : ℕ | Even (partitionNumber n)}.partialDensity Set.univ b) atTop ≤
    (1 / 2 : ℝ)

theorem main : H1 → H2 → type_of% @PartitionParity.parkin_shanks := by
  intro h1 h2
  let E : Set ℕ := {n : ℕ | Even (partitionNumber n)}
  let O : Set ℕ := {n : ℕ | Odd (partitionNumber n)}
  have h01 : ∀ b : ℕ, 0 ≤ E.partialDensity Set.univ b ∧ E.partialDensity Set.univ b ≤ 1 := by
    intro b
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    constructor
    · positivity
    · by_cases hden : (Set.Iio b).ncard = 0
      · simp [hden]
      · have hpos : (0 : ℝ) < ((Set.Iio b).ncard : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hden
        rw [div_le_one hpos]
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio b)
  have hbdd_up : atTop.IsBoundedUnder (· ≤ ·) (fun b : ℕ => E.partialDensity Set.univ b) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun b => (h01 b).2))⟩
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) (fun b : ℕ => E.partialDensity Set.univ b) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun b => (h01 b).1))⟩
  have hEven : E.HasDensity (1 / 2) :=
    tendsto_of_le_liminf_of_limsup_le h1 h2 hbdd_up hbdd_lo
  refine ⟨hEven, ?_⟩
  have hsub : Tendsto (fun b : ℕ => (1 : ℝ) - E.partialDensity Set.univ b) atTop (𝓝 (1 - 1 / 2)) :=
    tendsto_const_nhds.sub hEven
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hcard_pos : 0 < (Set.Iio b).ncard := by
    have hne : (Set.Iio b).Nonempty := ⟨0, hb⟩
    exact (Set.ncard_pos (Set.finite_Iio b)).mpr hne
  have hden_ne : ((Set.Iio b).ncard : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hdisj : Disjoint (E ∩ Set.Iio b) (O ∩ Set.Iio b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact (Nat.not_odd_iff_even.mpr hx1.1) hx2.1
  have hfin1 : (E ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
  have hfin2 : (O ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
  have hunion : (E ∩ Set.Iio b) ∪ (O ∩ Set.Iio b) = Set.Iio b := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, E, O, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, hxb⟩ | ⟨_, hxb⟩) <;> exact hxb
    · intro hxb
      rcases Nat.even_or_odd (partitionNumber x) with he | ho
      · exact Or.inl ⟨he, hxb⟩
      · exact Or.inr ⟨ho, hxb⟩
  have hsum_nat : (E ∩ Set.Iio b).ncard + (O ∩ Set.Iio b).ncard = (Set.Iio b).ncard := by
    rw [← Set.ncard_union_eq hdisj hfin1 hfin2, hunion]
  have hsum_real : ((E ∩ Set.Iio b).ncard : ℝ) + ((O ∩ Set.Iio b).ncard : ℝ) = ((Set.Iio b).ncard : ℝ) := by
    exact_mod_cast hsum_nat
  field_simp [hden_ne]
  linarith

end OMA.R_PartitionParity_parkin_shanks_R4
