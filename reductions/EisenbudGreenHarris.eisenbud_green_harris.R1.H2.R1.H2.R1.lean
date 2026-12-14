import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1
import Mathlib

/-!
# Assembling lex ideals from consecutive degrees

Work with a fixed monomial ideal P. In degree e, the slices of L + P
for lex ideals L form a chain. Thus a dimension bound on the next slice
gives an actual inclusion into the next chosen witness. To recover an
ordinary lex ideal, keep the largest lex segment inside each augmented
slice, including any intervening monomials of P. Removing the last
variable in the support proves that these segments are closed under
multiplication by variables.
-/

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1

open MvPolynomial
open OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1 (mem_monomialIdeal_iff_support)

variable {n : ℕ} {K : Type} [Field K]

private noncomputable abbrev slice (I : Ideal (MvPolynomial (Fin n) K)) (e : ℕ) :=
  I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e

private lemma finite_slice (I : Ideal (MvPolynomial (Fin n) K)) (e : ℕ) :
    FiniteDimensional K (slice I e) := by
  have : Module.Finite K (homogeneousSubmodule (Fin n) K e) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K e)
  exact Submodule.finiteDimensional_of_le inf_le_right

private lemma size_mono {I J : Ideal (MvPolynomial (Fin n) K)} (h : I ≤ J) (e : ℕ) :
    hilbertFunction I e ≤ hilbertFunction J e := by
  have := finite_slice J e
  exact Submodule.finrank_mono (show slice I e ≤ slice J e from
    fun _ hp => ⟨h hp.1, hp.2⟩)

private lemma step_mem {I : Ideal (MvPolynomial (Fin n) K)}
    {u : Fin n →₀ ℕ} (h : monomial u 1 ∈ I) (i : Fin n) :
    monomial (u + Finsupp.single i 1) 1 ∈ I := by
  rw [monomial_add_single, pow_one]
  exact I.mul_mem_right _ h

private lemma term_mem {I : Ideal (MvPolynomial (Fin n) K)}
    (hi : IsMonomialIdeal I) {p : MvPolynomial (Fin n) K} (hp : p ∈ I)
    {u : Fin n →₀ ℕ} (hu : u ∈ p.support) : monomial u 1 ∈ I := by
  let S := {v : Fin n →₀ ℕ | monomial v 1 ∈ I}
  have closed : ∀ v ∈ S, ∀ i : Fin n, v + Finsupp.single i 1 ∈ S :=
    fun _ hv i => step_mem hv i
  have sub : I ≤ Ideal.span ((fun v => monomial v (1 : K)) '' S) := by
    obtain ⟨T, ht⟩ := hi
    conv_lhs => rw [ht]
    apply Ideal.span_mono
    apply Set.image_mono
    intro v hv
    change monomial v 1 ∈ I
    rw [ht]
    exact Ideal.subset_span ⟨v, hv, rfl⟩
  exact (mem_monomialIdeal_iff_support closed p).mp (sub hp) u hu

private lemma split_term {L P : Ideal (MvPolynomial (Fin n) K)}
    (hl : IsMonomialIdeal L) (hp : IsMonomialIdeal P)
    {f : MvPolynomial (Fin n) K} (hf : f ∈ L + P)
    {u : Fin n →₀ ℕ} (hu : u ∈ f.support) :
    monomial u 1 ∈ L ∨ monomial u 1 ∈ P := by
  rw [Submodule.add_eq_sup, Submodule.mem_sup] at hf
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  exact (Finset.mem_union.mp (support_add hu)).imp (term_mem hl ha) (term_mem hp hb)

private lemma slice_le {L P J : Ideal (MvPolynomial (Fin n) K)}
    (hl : IsMonomialIdeal L) (hp : IsMonomialIdeal P) (e : ℕ)
    (h : ∀ u : Fin n →₀ ℕ, u.degree = e → monomial u 1 ∈ L → monomial u 1 ∈ J + P) :
    slice (L + P) e ≤ slice (J + P) e := by
  intro f hf
  refine ⟨?_, hf.2⟩
  change f ∈ J + P
  have hom := (mem_homogeneousSubmodule e f).mp hf.2
  rw [as_sum f]
  apply Ideal.sum_mem
  intro u hu
  have he : u.degree = e := by
    by_contra hne
    exact (mem_support_iff.mp hu) (hom.coeff_eq_zero hne)
  have hm : monomial u 1 ∈ J + P := by
    rcases split_term hl hp hf.1 hu with hm | hm
    · exact h u he hm
    · exact (show P ≤ J + P from le_sup_right) hm
  simpa [C_mul_monomial] using (J + P).mul_mem_left (C (coeff u f)) hm

private lemma compare_slices {L J P : Ideal (MvPolynomial (Fin n) K)}
    (hl : IsLexIdeal L) (hj : IsLexIdeal J) (hp : IsMonomialIdeal P)
    (e : ℕ) (hs : hilbertFunction (L + P) e ≤ hilbertFunction (J + P) e) :
    slice (L + P) e ≤ slice (J + P) e := by
  by_cases h : ∀ u : Fin n →₀ ℕ, u.degree = e → monomial u 1 ∈ L → monomial u 1 ∈ J + P
  · exact slice_le hl.1 hp e h
  push Not at h
  obtain ⟨u, hu, hul, huj⟩ := h
  have rev : slice (J + P) e ≤ slice (L + P) e := by
    apply slice_le hj.1 hp e
    intro v hv hvj
    apply (show L ≤ L + P from le_sup_left)
    rcases lt_trichotomy (toLex u) (toLex v) with lt | eq | gt
    · exact hl.2 v u (hv.trans hu.symm) lt hul
    · have : u = v := toLex.injective eq
      exact this ▸ hul
    · exact False.elim (huj ((show J ≤ J + P from le_sup_left)
        (hj.2 u v (hu.trans hv.symm) gt hvj)))
  have := finite_slice (L + P) e
  exact (Submodule.eq_of_le_of_finrank_le rev hs).ge

/-- Remove a variable of largest index, preserving the lex lower bound. -/
private lemma predecessor (u v : Fin n →₀ ℕ) (i : Fin n)
    (hd : v.degree = u.degree + 1) (h : toLex (u + Finsupp.single i 1) ≤ toLex v) :
    ∃ (w : Fin n →₀ ℕ) (j : Fin n), v = w + Finsupp.single j 1 ∧
      w.degree = u.degree ∧ toLex u ≤ toLex w := by
  have hn : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun hv => by simp [hv] at hd)
  let j := v.support.max' hn
  have hj : v j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hn)
  let w := v - Finsupp.single j 1
  have hw : v = w + Finsupp.single j 1 :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))).symm
  have he : w.degree = u.degree := by
    rw [hw, map_add, Finsupp.degree_single] at hd
    omega
  refine ⟨w, j, hw, he, ?_⟩
  by_contra! hlt
  obtain ⟨k, hk, hku⟩ := Finsupp.Lex.lt_iff.mp hlt
  change ∀ l < k, w l = u l at hk
  change w k < u k at hku
  have hkj : k < j := by
    by_contra! hjk
    have hsum : (∑ l, w l) < ∑ l, u l := by
      apply Finset.sum_lt_sum _ ⟨k, Finset.mem_univ _, hku⟩
      intro l _
      rcases lt_trichotomy l k with hl | rfl | hl
      · exact (hk l hl).le
      · exact hku.le
      · have hz : v l = 0 := by
          by_contra hne
          exact (hjk.trans_lt hl).not_ge (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hne))
        simp [w, hz]
    rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, he] at hsum
    exact (lt_irrefl _ hsum)
  have hwu : toLex v < toLex u := by
    rw [hw, Finsupp.Lex.lt_iff]
    refine ⟨k, ?_, ?_⟩
    · intro l hl
      simp [(hl.trans hkj).ne', hk l hl]
    · simpa [Finsupp.single_apply, hkj.ne'] using hku
  have hui : toLex u < toLex (u + Finsupp.single i 1) := by
    rw [Finsupp.Lex.lt_iff]
    refine ⟨i, ?_, by simp⟩
    intro l hl
    simp [hl.ne']
  exact hwu.not_ge (hui.le.trans h)

/-- Each local witness has the right size in one degree and may undershoot
in the next. There are no compatibility assumptions on different witnesses. -/
theorem assemble (I P : Ideal (MvPolynomial (Fin n) K)) (hp : IsMonomialIdeal P)
    (localBound : ∀ e : ℕ, ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction I e = hilbertFunction (L + P) e ∧
      hilbertFunction (L + P) (e + 1) ≤ hilbertFunction I (e + 1)) :
    ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + P) e := by
  classical
  choose A lexA exactA nextA using localBound
  have inc (e : ℕ) : slice (A e + P) (e + 1) ≤ slice (A (e + 1) + P) (e + 1) :=
    compare_slices (lexA e) (lexA (e + 1)) hp _ ((nextA e).trans_eq (exactA (e + 1)))
  let S : Set (Fin n →₀ ℕ) := {u | ∀ v : Fin n →₀ ℕ, v.degree = u.degree →
    toLex u ≤ toLex v → monomial v 1 ∈ A u.degree + P}
  have closed : ∀ u ∈ S, ∀ i : Fin n, u + Finsupp.single i 1 ∈ S := by
    intro u hu i v hd hlex
    rw [map_add, Finsupp.degree_single] at hd ⊢
    obtain ⟨w, j, hw, he, hwu⟩ := predecessor u v i hd hlex
    have mv : monomial v 1 ∈ A u.degree + P := by
      rw [hw]
      exact step_mem (hu w he hwu) j
    have hhom := (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial (1 : K) hd)
    exact (inc u.degree ⟨mv, hhom⟩).1
  let L := Ideal.span ((fun u => monomial u (1 : K)) '' S)
  have memL (u : Fin n →₀ ℕ) : monomial u 1 ∈ L ↔ u ∈ S := by
    unfold L
    rw [mem_monomialIdeal_iff_support closed]
    simp [support_monomial]
  have lexL : IsLexIdeal L := by
    refine ⟨⟨S, rfl⟩, ?_⟩
    intro u v hd hlt hv
    apply (memL u).mpr
    intro w hw hwu
    rw [hd]
    exact (memL v).mp hv w (hw.trans hd) (hlt.le.trans hwu)
  refine ⟨L, lexL, fun e => ?_⟩
  have eq : slice (A e + P) e = slice (L + P) e := by
    apply le_antisymm
    · apply slice_le (lexA e).1 hp e
      intro u he hu
      apply (show L ≤ L + P from le_sup_left)
      apply (memL u).mpr
      intro v hv hle
      rw [he]
      apply (show A e ≤ A e + P from le_sup_left)
      rcases hle.eq_or_lt with eq | lt
      · exact (show u = v from toLex.injective eq) ▸ hu
      · exact (lexA e).2 v u hv lt hu
    · apply slice_le lexL.1 hp e
      intro u he hu
      have hm := (memL u).mp hu u rfl le_rfl
      rwa [he] at hm
  rw [exactA e]
  change Module.finrank K (slice (A e + P) e) = Module.finrank K (slice (L + P) e)
  rw [eq]

private lemma powers_monomial {c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ) :
    IsMonomialIdeal (purePowersIdeal hc d : Ideal (MvPolynomial (Fin n) K)) := by
  refine ⟨Set.range fun i => Finsupp.single (Fin.castLE hc i) (d i), ?_⟩
  rw [purePowersIdeal, ← Set.range_comp]
  simp only [Function.comp_def, X_pow_eq_monomial]

/-- The ideal generated by the regular sequence alone has the same
graded dimensions as the pure powers. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] {c : ℕ} (hc : c ≤ n), 6 ≤ c →
    ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
      (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
      ∀ (f : Fin c → MvPolynomial (Fin n) K),
        (∀ i, (f i).IsHomogeneous (d i)) →
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
        ∀ e, hilbertFunction (Ideal.span (Set.range f)) e =
          hilbertFunction (purePowersIdeal hc d : Ideal (MvPolynomial (Fin n) K)) e

/-- Single degree growth problem. Enlarge the degree e piece of the
sequence ideal to a subspace W. Use only the ideal generated by the
sequence and W to measure the available dimension in degree e + 1. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] {c : ℕ} (hc : c ≤ n), 6 ≤ c →
    ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
      (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
      ∀ (f : Fin c → MvPolynomial (Fin n) K),
        (∀ i, (f i).IsHomogeneous (d i)) →
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
        ∀ (e : ℕ) (W : Submodule K (MvPolynomial (Fin n) K)),
          (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e < W →
          W ≤ homogeneousSubmodule (Fin n) K e →
          ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
            Module.finrank K W = hilbertFunction (L + purePowersIdeal hc d) e ∧
            hilbertFunction (L + purePowersIdeal hc d) (e + 1) ≤
              hilbertFunction (Ideal.span (Set.range f ∪ (W : Set _))) (e + 1)

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1.H2 := by
  intro regular growth n K _ _ c hc hc6 d hd hd2 slow I _ _ _ f hfd hfi hf
  let F := Ideal.span (Set.range f)
  let P : Ideal (MvPolynomial (Fin n) K) := purePowersIdeal hc d
  have hF : F ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hfi)
  apply assemble I P (powers_monomial hc d)
  intro e
  have sub : slice F e ≤ slice I e := fun _ hx => ⟨hF hx.1, hx.2⟩
  rcases sub.eq_or_lt with eq | lt
  · have reg : ∀ m, hilbertFunction F m = hilbertFunction P m :=
      regular n K hc hc6 d hd hd2 slow f hfd hf
    have emptyLex : IsLexIdeal (⊥ : Ideal (MvPolynomial (Fin n) K)) := by
      refine ⟨⟨∅, by simp⟩, fun _ v _ _ hv => ?_⟩
      have hz := congrArg (coeff v) (Ideal.mem_bot.mp hv)
      simp at hz
    refine ⟨⊥, emptyLex, ?_, ?_⟩
    · rw [Submodule.add_eq_sup, bot_sup_eq, ← reg e]
      change Module.finrank K (slice I e) = Module.finrank K (slice F e)
      rw [eq]
    · rw [Submodule.add_eq_sup, bot_sup_eq, ← reg (e + 1)]
      exact size_mono hF _
  · obtain ⟨L, hl, exactL, nextL⟩ :=
      growth n K hc hc6 d hd hd2 slow f hfd hf e (slice I e) lt inf_le_right
    refine ⟨L, hl, exactL, nextL.trans (size_mono ?_ _)⟩
    apply Ideal.span_le.mpr
    rintro x (⟨i, rfl⟩ | hx)
    · exact hfi i
    · exact hx.1

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1
