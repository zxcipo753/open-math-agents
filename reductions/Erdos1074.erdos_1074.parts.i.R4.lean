import FormalConjectures.ErdosProblems.«1074»

/-!
# Even-vs-Odd Disjoint Density Additivity Split of Erdos Problem 1074 (Part i)

Splits existence of the natural density of `Erdos1074.EHSNumbers` into the even and odd
subsets `EHSNumbers ∩ {n | Even n}` and `EHSNumbers ∩ {n | Odd n}`, proving disjoint
additivity of `Set.partialDensity` in `main`.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R4

open Filter Set Erdos1074
open scoped Topology

/-- Existence of the natural density of even EHS numbers. -/
def H1 : Prop :=
  ∃ c₁ : ℝ, (EHSNumbers ∩ {n : ℕ | Even n}).HasDensity c₁

/-- Existence of the natural density of odd EHS numbers. -/
def H2 : Prop :=
  ∃ c₂ : ℝ, (EHSNumbers ∩ {n : ℕ | Odd n}).HasDensity c₂

theorem main : H1 → H2 → type_of% @Erdos1074.erdos_1074.parts.i := by
  intro h1 h2
  rcases h1 with ⟨c₁, hc₁⟩
  rcases h2 with ⟨c₂, hc₂⟩
  refine ⟨c₁ + c₂, ?_⟩
  have hsum : Tendsto
      (fun b : ℕ =>
        (EHSNumbers ∩ {n : ℕ | Even n}).partialDensity Set.univ b +
        (EHSNumbers ∩ {n : ℕ | Odd n}).partialDensity Set.univ b)
      atTop (𝓝 (c₁ + c₂)) := hc₁.add hc₂
  refine hsum.congr (fun b => ?_)
  simp only [Set.partialDensity, Set.inter_univ]
  rw [← add_div]
  congr 1
  have hdisj : Disjoint
      (EHSNumbers ∩ {n : ℕ | Even n} ∩ Set.Iio b)
      (EHSNumbers ∩ {n : ℕ | Odd n} ∩ Set.Iio b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact (Nat.not_odd_iff_even.mpr hx1.1.2) hx2.1.2
  have hfin1 : (EHSNumbers ∩ {n : ℕ | Even n} ∩ Set.Iio b).Finite :=
    (Set.finite_Iio b).subset Set.inter_subset_right
  have hfin2 : (EHSNumbers ∩ {n : ℕ | Odd n} ∩ Set.Iio b).Finite :=
    (Set.finite_Iio b).subset Set.inter_subset_right
  have hunion :
      (EHSNumbers ∩ {n : ℕ | Even n} ∩ Set.Iio b) ∪
      (EHSNumbers ∩ {n : ℕ | Odd n} ∩ Set.Iio b) =
      EHSNumbers ∩ Set.Iio b := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨⟨hx, _⟩, hxb⟩ | ⟨⟨hx, _⟩, hxb⟩) <;> exact ⟨hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      rcases Nat.even_or_odd x with he | ho
      · exact Or.inl ⟨⟨hx, he⟩, hxb⟩
      · exact Or.inr ⟨⟨hx, ho⟩, hxb⟩
  rw [← Nat.cast_add, ← Set.ncard_union_eq hdisj hfin1 hfin2, hunion]

end OMA.R_Erdos1074_erdos_1074_parts_i_R4
