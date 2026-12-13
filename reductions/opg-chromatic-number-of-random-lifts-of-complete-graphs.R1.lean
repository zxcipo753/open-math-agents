import OMAStatements.S_opg_chromatic_number_of_random_lifts_of_complete_graphs

namespace OMA.R_opg_chromatic_number_of_random_lifts_of_complete_graphs_R1

open OMA.S_opg_chromatic_number_of_random_lifts_of_complete_graphs

/-- Concentration on `{3, 4}`: the probabilities that a uniformly random `h`-lift of `K_5` has
chromatic number `2` or `5` both tend to `0` as `h → ∞`. -/
def H1 : Prop :=
  Filter.Tendsto (fun h : ℕ => probChromatic h 2) Filter.atTop (nhds 0) ∧
  Filter.Tendsto (fun h : ℕ => probChromatic h 5) Filter.atTop (nhds 0)

/-- Zero-one dichotomy for 3-colorability of random `h`-lifts of `K_5`: the probability of having
chromatic number `3` tends either to `1` or to `0` as `h → ∞`. -/
def H2 : Prop :=
  Filter.Tendsto (fun h : ℕ => probChromatic h 3) Filter.atTop (nhds 1) ∨
  Filter.Tendsto (fun h : ℕ => probChromatic h 3) Filter.atTop (nhds 0)

section

/-- Every `h`-lift of `K_5` is 5-colorable via projection onto the base vertex in `Fin 5`. -/
private lemma lift_colorable_five {h : ℕ} (σ : K5Edge → Equiv.Perm (Fin h)) :
    (lift σ).Colorable 5 := by
  refine ⟨SimpleGraph.Coloring.mk Prod.fst ?_⟩
  intro x y hadj
  unfold lift at hadj
  rw [SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with ⟨hlt, _⟩ | ⟨hlt, _⟩
  · exact ne_of_lt hlt
  · exact ne_of_gt hlt

/-- For `h ≥ 1`, every `h`-lift of `K_5` contains an edge and therefore has chromatic number `≥ 2`. -/
private lemma lift_two_le_chromaticNumber {h : ℕ} (hh : 1 ≤ h)
    (σ : K5Edge → Equiv.Perm (Fin h)) : (2 : ℕ∞) ≤ (lift σ).chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hle1 : (lift σ).chromaticNumber ≤ (1 : ℕ) := by
    cases hc : (lift σ).chromaticNumber with
    | top => rw [hc] at hlt; simp at hlt
    | coe m =>
      rw [hc] at hlt
      have hm : m < 2 := by exact_mod_cast hlt
      have : m ≤ 1 := by omega
      exact_mod_cast this
  have hcol1 : (lift σ).Colorable 1 :=
    (SimpleGraph.chromaticNumber_le_iff_colorable).mp hle1
  rcases hcol1 with ⟨c⟩
  let a0 : Fin h := ⟨0, by omega⟩
  let e01 : K5Edge := ⟨(0, 1), by decide⟩
  let x : Fin 5 × Fin h := (0, a0)
  let y : Fin 5 × Fin h := (1, σ e01 a0)
  have hadj : (lift σ).Adj x y := by
    unfold lift
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ⟨show (0 : Fin 5) < 1 by decide, rfl⟩⟩
    intro heq
    have h01 : (0 : Fin 5) = 1 := congrArg Prod.fst heq
    exact absurd h01 (by decide)
  exact c.valid hadj (Subsingleton.elim (c x) (c y))

/-- For `h ≥ 1`, every `h`-lift of `K_5` has chromatic number in `{2, 3, 4, 5}`. -/
private lemma lift_chromaticNumber_cases {h : ℕ} (hh : 1 ≤ h)
    (σ : K5Edge → Equiv.Perm (Fin h)) :
    (lift σ).chromaticNumber = 2 ∨ (lift σ).chromaticNumber = 3 ∨
    (lift σ).chromaticNumber = 4 ∨ (lift σ).chromaticNumber = 5 := by
  have hge2 := lift_two_le_chromaticNumber hh σ
  have hle5 : (lift σ).chromaticNumber ≤ (5 : ℕ) :=
    (lift_colorable_five σ).chromaticNumber_le
  cases hc : (lift σ).chromaticNumber with
  | top => rw [hc] at hle5; simp at hle5
  | coe m =>
    rw [hc] at hge2 hle5
    have hm2 : 2 ≤ m := by exact_mod_cast hge2
    have hm5 : m ≤ 5 := by exact_mod_cast hle5
    have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl

/-- Exact probability partition: for every `h ≥ 1`,
`probChromatic h 2 + probChromatic h 3 + probChromatic h 4 + probChromatic h 5 = 1`. -/
private lemma probChromatic_sum_eq_one {h : ℕ} (hh : 1 ≤ h) :
    probChromatic h 2 + probChromatic h 3 + probChromatic h 4 + probChromatic h 5 = 1 := by
  classical
  let Ω := K5Edge → Equiv.Perm (Fin h)
  let S : ℕ∞ → Finset Ω := fun k => Finset.univ.filter fun σ : Ω => (lift σ).chromaticNumber = k
  have hdisj : ∀ a b : ℕ∞, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro σ ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact hab (h1.symm.trans h2)
  have hunion : ((S 2 ∪ S 3) ∪ S 4) ∪ S 5 = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S, Finset.mem_filter, true_and]
    rcases lift_chromaticNumber_cases hh σ with h2 | h3 | h4 | h5
    · exact Or.inl (Or.inl (Or.inl h2))
    · exact Or.inl (Or.inl (Or.inr h3))
    · exact Or.inl (Or.inr h4)
    · exact Or.inr h5
  have hd23 : Disjoint (S 2) (S 3) := hdisj 2 3 (by decide)
  have hd234 : Disjoint (S 2 ∪ S 3) (S 4) :=
    Finset.disjoint_union_left.mpr ⟨hdisj 2 4 (by decide), hdisj 3 4 (by decide)⟩
  have hd2345 : Disjoint ((S 2 ∪ S 3) ∪ S 4) (S 5) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hdisj 2 5 (by decide), hdisj 3 5 (by decide)⟩, hdisj 4 5 (by decide)⟩
  have hcard : (S 2).card + (S 3).card + (S 4).card + (S 5).card = Fintype.card Ω := by
    calc
      (S 2).card + (S 3).card + (S 4).card + (S 5).card
          = (S 2 ∪ S 3).card + (S 4).card + (S 5).card := by
            rw [Finset.card_union_of_disjoint hd23]
      _ = ((S 2 ∪ S 3) ∪ S 4).card + (S 5).card := by
            rw [Finset.card_union_of_disjoint hd234]
      _ = (((S 2 ∪ S 3) ∪ S 4) ∪ S 5).card := by
            rw [Finset.card_union_of_disjoint hd2345]
      _ = (Finset.univ : Finset Ω).card := by rw [hunion]
      _ = Fintype.card Ω := Finset.card_univ
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩
    exact_mod_cast (ne_of_gt hpos)
  unfold probChromatic
  have hcard_r : ((S 2).card : ℝ) + ((S 3).card : ℝ) + ((S 4).card : ℝ) + ((S 5).card : ℝ) =
      (Fintype.card Ω : ℝ) := by exact_mod_cast hcard
  have hS_eq : ∀ k : ℕ∞,
      (Finset.univ.filter fun σ : Ω => (lift σ).chromaticNumber = k).card = (S k).card := by
    intro k
    congr 1
  simp only [Ω, S] at hcard_r hne ⊢
  calc
    (((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 2).card : ℝ) /
        (Fintype.card (K5Edge → Equiv.Perm (Fin h)) : ℝ)) +
      (((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 3).card : ℝ) /
        (Fintype.card (K5Edge → Equiv.Perm (Fin h)) : ℝ)) +
      (((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 4).card : ℝ) /
        (Fintype.card (K5Edge → Equiv.Perm (Fin h)) : ℝ)) +
      (((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 5).card : ℝ) /
        (Fintype.card (K5Edge → Equiv.Perm (Fin h)) : ℝ))
      = (((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 2).card : ℝ) +
          ((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 3).card : ℝ) +
          ((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 4).card : ℝ) +
          ((Finset.univ.filter fun σ : K5Edge → Equiv.Perm (Fin h) => (lift σ).chromaticNumber = 5).card : ℝ)) /
          (Fintype.card (K5Edge → Equiv.Perm (Fin h)) : ℝ) := by ring
    _ = (Fintype.card (K5Edge → Equiv.Perm (Fin h)) : ℝ) /
          (Fintype.card (K5Edge → Equiv.Perm (Fin h)) : ℝ) := by rw [hcard_r]
    _ = 1 := div_self hne

end

theorem main : H1 → H2 → type_of% @OMA.S_opg_chromatic_number_of_random_lifts_of_complete_graphs.main := by
  rintro ⟨ht2, ht5⟩ (ht3_one | ht3_zero)
  · exact ⟨3, ht3_one⟩
  · refine ⟨4, ?_⟩
    have hlim : Filter.Tendsto
        (fun h : ℕ => 1 - probChromatic h 2 - probChromatic h 3 - probChromatic h 5)
        Filter.atTop (nhds (1 - 0 - 0 - 0)) :=
      ((tendsto_const_nhds.sub ht2).sub ht3_zero).sub ht5
    have hlim1 : Filter.Tendsto
        (fun h : ℕ => 1 - probChromatic h 2 - probChromatic h 3 - probChromatic h 5)
        Filter.atTop (nhds 1) := by simpa using hlim
    refine hlim1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    have hsum := probChromatic_sum_eq_one hh
    linarith

end OMA.R_opg_chromatic_number_of_random_lifts_of_complete_graphs_R1
