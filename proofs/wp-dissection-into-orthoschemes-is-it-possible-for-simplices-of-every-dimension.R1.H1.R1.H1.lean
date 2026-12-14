import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1
import Mathlib

/-!
Dissection by ordered barycentric coordinates. Write the squared edge lengths
as a sum of two vertex parameters. On each ordered prefix take the weighted
center with weights reciprocal to the parameters. A zero parameter, if present,
is placed last and gives its vertex as the final center.
-/

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
open Finset
open scoped Topology
noncomputable section
namespace OrderedFaces
variable {d : ℕ}

private def Good (a : Fin (d + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ i, i < Fin.last d → 0 < a i

private def raw (a : Fin (d + 1) → ℝ) (k i : Fin (d + 1)) : ℝ :=
  if a k = 0 then (if i = k then 1 else 0)
  else if i ≤ k then (a i)⁻¹ else 0

private def mass (a : Fin (d + 1) → ℝ) (k : Fin (d + 1)) : ℝ := ∑ i, raw a k i
private def wt (a : Fin (d + 1) → ℝ) (k i : Fin (d + 1)) : ℝ := raw a k i / mass a k
private def center (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (a : Fin (d + 1) → ℝ) (k : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) := ∑ i, wt a k i • v i

variable {a : Fin (d + 1) → ℝ} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}

private lemma raw_nn (ha : Good a) (k i : Fin (d + 1)) : 0 ≤ raw a k i := by
  have := ha.1 i
  unfold raw
  split_ifs <;> positivity

private lemma mass_pos (ha : Good a) (k : Fin (d + 1)) : 0 < mass a k := by
  refine sum_pos' (fun i _ => raw_nn ha k i) ⟨k, mem_univ k, ?_⟩
  by_cases h : a k = 0
  · simp [raw, h]
  · simpa [raw, h] using lt_of_le_of_ne (ha.1 k) (Ne.symm h)

private lemma wt_sum (ha : Good a) (k : Fin (d + 1)) : ∑ i, wt a k i = 1 := by
  unfold wt
  rw [← sum_div]
  exact div_self (mass_pos ha k).ne'

private lemma wt_out {k i : Fin (d + 1)} (h : k < i) : wt a k i = 0 := by
  simp [wt, raw, h.ne', h.not_ge]

private lemma wt_score (ha : Good a) {i k : Fin (d + 1)} (h : i ≤ k) :
    wt a k i * a i = if a k = 0 then 0 else (mass a k)⁻¹ := by
  by_cases hk : a k = 0
  · by_cases hi : i = k
    · subst i
      simp [hk]
    · simp [wt, raw, hk, hi]
  · have hi : a i ≠ 0 := by
      rcases h.eq_or_lt with rfl | hl
      · exact hk
      · exact (ha.2 i (hl.trans_le (Fin.le_last k))).ne'
    simp [wt, raw, hk, h, div_mul_eq_mul_div, hi, one_div]

private def diff (s : Fin (d + 1) → ℝ) (k : Fin (d + 1)) : ℝ :=
  s k - Fin.lastCases (motive := fun _ => ℝ) 0 (fun i => s i.succ) k

/-- Successive differences give the coefficients of the nested faces. -/
private lemma telescope (s : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    ∑ k, (if i ≤ k then diff s k else 0) = s i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [sum_eq_single_of_mem (Fin.last d) (mem_univ _) (fun k _ hk =>
      if_neg (Fin.lt_last_iff_ne_last.mpr hk).not_ge)]
    simp [diff]
  | cast i ih =>
    have h (k : Fin (d + 1)) : (if i.castSucc ≤ k then diff s k else 0) =
        (if i.castSucc = k then diff s k else 0) +
        (if i.succ ≤ k then diff s k else 0) := by
      have hc : i.castSucc.val = i.val := rfl
      have hs : i.succ.val = i.val + 1 := rfl
      split_ifs <;> first | omega | simp
    simp_rw [h]
    rw [sum_add_distrib, ih, sum_ite_eq, if_pos (mem_univ _)]
    simp [diff]

private lemma reconstruct (ha : Good a) (w : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    let s := fun j => w j * a j
    let t := fun k => if a k = 0 then w k else diff s k
    ∑ k, t k * raw a k i = w i := by
  intro s t
  by_cases hi : a i = 0
  · have hil : i = Fin.last d := by
      by_contra h
      exact (ha.2 i (Fin.lt_last_iff_ne_last.mpr h)).ne' hi
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => by
      have h : k < i := lt_of_le_of_ne ((Fin.le_last k).trans hil.ge) hk
      simp [raw, h.ne', h.not_ge])]
    simp [t, raw, hi]
  apply mul_right_cancel₀ hi
  rw [sum_mul]
  change _ = s i
  refine Eq.trans ?_ (telescope s i)
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : a k = 0
  · have hkl : k = Fin.last d := by
      by_contra h
      exact (ha.2 k (Fin.lt_last_iff_ne_last.mpr h)).ne' hk
    have hik : i ≠ k := fun h => hi (h ▸ hk)
    subst k
    simp [raw, hk, hik, diff, s]
  by_cases hik : i ≤ k
  · simp [raw, hk, hik, t, hi]
  · simp [raw, hk, hik]


private lemma weights (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Fin (d + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | ∃ w : Fin (d + 1) → ℝ,
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y}
  refine convexHull_min (t := S) ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    refine ⟨fun i => if i = j then 1 else 0, fun i => by dsimp; split <;> norm_num, by simp, ?_⟩
    simp [ite_smul]
  · rintro _ ⟨w, hw, sw, rfl⟩ _ ⟨u, hu, su, rfl⟩ b c hb hc hbc
    refine ⟨fun i => b * w i + c * u i,
      fun i => add_nonneg (mul_nonneg hb (hw i)) (mul_nonneg hc (hu i)), ?_, ?_⟩
    · simp [sum_add_distrib, ← mul_sum, sw, su, hbc]
    · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]

private lemma covered (ha : Good a) (w : Fin (d + 1) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sw : ∑ i, w i = 1) (hs : Antitone (fun i => w i * a i)) :
    ∑ i, w i • v i ∈ convexHull ℝ (Set.range (center v a)) := by
  let s := fun i => w i * a i
  let t := fun k => if a k = 0 then w k else diff s k
  let u := fun k => t k * mass a k
  have ht (k) : 0 ≤ t k := by
    unfold t
    split
    · exact hw k
    · unfold diff
      cases k using Fin.lastCases with
      | last => simpa using mul_nonneg (hw (Fin.last d)) (ha.1 (Fin.last d))
      | cast k =>
        rw [Fin.lastCases_castSucc]
        exact sub_nonneg.mpr (hs Fin.castSucc_lt_succ.le)
  have hrec (i) : ∑ k, u k * wt a k i = w i := by
    refine Eq.trans (sum_congr rfl fun k _ => ?_) (reconstruct ha w i)
    change t k * mass a k * (raw a k i / mass a k) = t k * raw a k i
    have := (mass_pos ha k).ne'
    field_simp
  have hu : ∑ k, u k = 1 := by
    calc
      _ = ∑ k, ∑ i, u k * wt a k i := by simp_rw [← mul_sum, wt_sum ha, mul_one]
      _ = 1 := by rw [sum_comm]; simp_rw [hrec, sw]
  have hh := (convex_convexHull ℝ (Set.range (center v a))).sum_mem
    (t := univ) (w := u) (z := center v a)
    (fun k _ => mul_nonneg (ht k) (mass_pos ha k).le) hu
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  unfold center at hh
  simp_rw [smul_sum, smul_smul] at hh
  rw [sum_comm] at hh
  simp_rw [← sum_smul, hrec] at hh
  exact hh

private def Edges (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (a : Fin (d + 1) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ‖v i - v j‖ ^ 2 = a i + a j

private def offset (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (a : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  (‖v i‖ ^ 2 - a i) / 2

private def score (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (a : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) : ℝ :=
  offset v a i - inner ℝ (v i) x

/-- The score order is the reverse order of the scaled barycentric coordinates. -/
private lemma score_center (he : Edges v a) (ha : Good a) (k i : Fin (d + 1)) :
    score v a (center v a k) i =
      -(∑ j, wt a k j * offset v a j) - wt a k i * a i := by
  have h (j : Fin (d + 1)) : inner ℝ (v i) (v j) =
      offset v a i + offset v a j + (if j = i then a i else 0) := by
    unfold offset
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      ring
    · rw [if_neg hji]
      have hh := he i j (Ne.symm hji)
      rw [norm_sub_sq_real] at hh
      linarith
  unfold score center
  rw [inner_sum]
  simp_rw [real_inner_smul_right, h, mul_add, mul_ite, mul_zero, sum_add_distrib]
  rw [← sum_mul, wt_sum ha, sum_ite_eq', if_pos (mem_univ _)]
  ring

private lemma tied (he : Edges v a) (ha : Good a) {k i j : Fin (d + 1)} (hi : i ≤ k) (hj : j ≤ k) :
    score v a (center v a k) i = score v a (center v a k) j := by
  rw [score_center he ha, score_center he ha, wt_score ha hi, wt_score ha hj]

private lemma ordered (he : Edges v a) (ha : Good a) (k : Fin (d + 1)) :
    Monotone (score v a (center v a k)) := by
  intro i j hij
  by_cases hj : j ≤ k
  · exact (tied he ha (hij.trans hj) hj).le
  rw [score_center he ha, score_center he ha, wt_out (lt_of_not_ge hj), zero_mul, sub_zero]
  exact sub_le_self _ (mul_nonneg
    (div_nonneg (raw_nn ha _ _) (mass_pos ha _).le) (ha.1 i))

private lemma orthogonal (he : Edges v a) (ha : Good a) {i j : Fin d} (h : i < j) :
    inner ℝ (center v a i.succ - center v a i.castSucc)
      (center v a j.succ - center v a j.castSucc) = 0 := by
  let y := center v a j.succ - center v a j.castSucc
  have same (l : Fin (d + 1)) (hl : l ≤ j.castSucc) :
      inner ℝ (v l) y = inner ℝ (v j.castSucc) y := by
    have h₁ := tied he ha hl (le_refl j.castSucc)
    have h₂ := tied he ha (hl.trans Fin.castSucc_lt_succ.le) Fin.castSucc_lt_succ.le
    unfold score at h₁ h₂
    unfold y
    rw [inner_sub_right, inner_sub_right]
    linarith
  have step (k : Fin (d + 1)) (hk : k ≤ j.castSucc) :
      inner ℝ (center v a k) y = inner ℝ (v j.castSucc) y := by
    unfold center
    rw [sum_inner]
    calc
      _ = ∑ l, wt a k l * inner ℝ (v j.castSucc) y := by
        refine sum_congr rfl fun l _ => ?_
        rw [real_inner_smul_left]
        rcases le_or_gt l k with hl | hl
        · rw [same l (hl.trans hk)]
        · rw [wt_out hl, zero_mul, zero_mul]
      _ = _ := by rw [← sum_mul, wt_sum ha, one_mul]
  have hij : i.succ ≤ j.castSucc := h
  change inner ℝ _ y = 0
  rw [inner_sub_left, step _ hij, step _ (Fin.castSucc_lt_succ.le.trans hij), sub_self]

private lemma piece (he : Edges v a) (ha : Good a) :
    IsOrthoscheme (convexHull ℝ (Set.range (center v a))) := by
  refine ⟨center v a, ?_, ?_, rfl⟩
  · intro i hi
    have ht := tied he ha (i := i.castSucc) (j := i.succ) Fin.castSucc_lt_succ.le le_rfl
    rw [sub_eq_zero.mp hi, score_center he ha, score_center he ha,
      wt_score ha le_rfl, if_neg (ha.2 i.castSucc (Fin.castSucc_lt_last i)).ne',
      wt_out Fin.castSucc_lt_succ, zero_mul] at ht
    linarith [inv_pos.mpr (mass_pos ha i.castSucc)]
  · intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact orthogonal he ha h
    · rw [real_inner_comm]
      exact orthogonal he ha h

private lemma monotone_on_piece (he : Edges v a) (ha : Good a) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (Set.range (center v a))) :
    Monotone (score v a x) := by
  intro i j hij
  refine convexHull_min
    (t := {y | score v a y i ≤ score v a y j}) ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    exact ordered he ha k hij
  · intro y hy z hz b c hb hc hbc
    change score v a y i ≤ score v a y j at hy
    change score v a z i ≤ score v a z j at hz
    change score v a _ i ≤ score v a _ j
    unfold score at *
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hy hb, mul_le_mul_of_nonneg_left hz hc,
      congrArg (fun r : ℝ => r * offset v a i) hbc,
      congrArg (fun r : ℝ => r * offset v a j) hbc]

/-- Moving in an edge direction rules out a tie in the interior. -/
private lemma strict_inside (he : Edges v a) (ha : Good a) (hv : Function.Injective v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (convexHull ℝ (Set.range (center v a)))) :
    StrictMono (score v a x) := by
  intro i j hij
  let u := v j - v i
  have hu : 0 < inner ℝ u u := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne hij.ne')))
  have ht : Filter.Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • u) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, htx⟩ := (hp.and (ht.eventually (isOpen_interior.eventually_mem hx))).exists
  have hh := monotone_on_piece he ha (interior_subset htx) hij.le
  have hpos := mul_pos ht0 hu
  rw [show inner ℝ u u = inner ℝ (v j) u - inner ℝ (v i) u from inner_sub_left _ _ _] at hpos
  unfold score at hh ⊢
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hh
  linarith only [hh, hpos]

/-- Break ties at zero by putting the exceptional vertex last. -/
private lemma arrange (he : Edges v a) (hv : Function.Injective v)
    (ha : ∀ i, 0 ≤ a i) (w : Fin (d + 1) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ σ : Equiv.Perm (Fin (d + 1)), Good (a ∘ σ) ∧
      Antitone (fun i => w (σ i) * a (σ i)) := by
  let f := fun i => if a i = 0 then (1 : ℝ) else -(w i * a i)
  let σ := Tuple.sort f
  have hsort : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hg : Good (a ∘ σ) := by
    refine ⟨fun i => ha _, fun i hi => ?_⟩
    change 0 < a (σ i)
    by_contra! hh
    have hi0 := le_antisymm hh (ha _)
    have hl : a (σ (Fin.last d)) ≠ 0 := by
      intro hl0
      have h := he _ _ (σ.injective.ne hi.ne)
      have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne (σ.injective.ne hi.ne))))
      rw [hi0, hl0] at h
      linarith
    have hs := hsort hi.le
    simp only [Function.comp_apply, f, if_pos hi0, if_neg hl] at hs
    linarith [mul_nonneg (hw (σ (Fin.last d))) (ha (σ (Fin.last d)))]
  refine ⟨σ, hg, ?_⟩
  intro i j hij
  by_cases hj : a (σ j) = 0
  · change w (σ j) * a (σ j) ≤ w (σ i) * a (σ i)
    rw [hj, mul_zero]
    exact mul_nonneg (hw _) (ha _)
  rcases hij.eq_or_lt with h | h
  · rw [h]
  have hi : a (σ i) ≠ 0 := (hg.2 i (h.trans_le (Fin.le_last _))).ne'
  have hs := hsort hij
  simpa only [Function.comp_apply, f, if_neg hi, if_neg hj, neg_le_neg_iff] using hs

private def Dissects (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

private lemma dissect (he : Edges v a) (hv : Function.Injective v)
    (ha : ∀ i, 0 ≤ a i) : Dissects v := by
  classical
  let P := {σ : Equiv.Perm (Fin (d + 1)) // Good (a ∘ σ)}
  let e := (Fintype.equivFin P).symm
  let σ := fun i => (e i).val
  let C := fun i => center (v ∘ σ i) (a ∘ σ i)
  let T := fun i => convexHull ℝ (Set.range (C i))
  have good (i) : Good (a ∘ σ i) := (e i).property
  have edges (i) : Edges (v ∘ σ i) (a ∘ σ i) :=
    fun j k hjk => he _ _ ((σ i).injective.ne hjk)
  refine ⟨Fintype.card P, T, fun i => piece (edges i) (good i), ?_, ?_⟩
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun i => convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨k, rfl⟩
      exact (convex_convexHull ℝ (Set.range v)).sum_mem
        (w := wt (a ∘ σ i) k) (z := v ∘ σ i)
        (fun j _ => div_nonneg (raw_nn (good i) _ _) (mass_pos (good i) _).le)
        (wt_sum (good i) k) (fun j _ => subset_convexHull ℝ _ (Set.mem_range_self _))
    · intro x hx
      obtain ⟨w, hw, sw, rfl⟩ := weights v hx
      obtain ⟨τ, hg, hs⟩ := arrange he hv ha w hw
      obtain ⟨i, hi⟩ := e.surjective (⟨τ, hg⟩ : P)
      have hσ : σ i = τ := congrArg Subtype.val hi
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change _ ∈ convexHull ℝ (Set.range (center (v ∘ σ i) (a ∘ σ i)))
      rw [hσ, ← Equiv.sum_comp τ (fun j => w j • v j)]
      exact covered (v := v ∘ τ) hg (w ∘ τ) (fun j => hw _)
        ((Equiv.sum_comp τ w).trans sw) hs
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => hij ?_
    have unique (l) (hl : x ∈ interior (T l)) : σ l = Tuple.sort (score v a x) := by
      have hs : StrictMono (score v a x ∘ σ l) :=
        strict_inside (edges l) (good l) (hv.comp (σ l).injective) hl
      exact Tuple.eq_sort_iff.mpr ⟨hs.monotone, fun _ _ h h' => ((hs h).ne h').elim⟩
    exact e.injective (Subtype.ext ((unique i hxi).trans (unique j hxj).symm))

private lemma regular (hv : AffineIndependent ℝ v) {r : ℝ} (hr : 0 < r)
    (hd : ∀ i j, i ≠ j → ‖v i - v j‖ = r) : Dissects v := by
  refine dissect (a := fun _ => r ^ 2 / 2) ?_ hv.injective (fun _ => by positivity)
  intro i j hij
  rw [hd i j hij]
  ring

private lemma rightCorner (hv : AffineIndependent ℝ v) (o : Fin (d + 1))
    (ho : ∀ j k, j ≠ o → k ≠ o → j ≠ k →
      inner ℝ (v j - v o) (v k - v o) = 0) : Dissects v := by
  refine dissect (a := fun i => ‖v i - v o‖ ^ 2) ?_ hv.injective
    (fun _ => sq_nonneg _)
  intro i j hij
  by_cases hi : i = o
  · subst i
    simp [norm_sub_rev (v o) (v j)]
  by_cases hj : j = o
  · subst j
    simp
  rw [show v i - v j = (v i - v o) - (v j - v o) by abel,
    norm_sub_sq_real, ho i j hi hj hij, mul_zero, sub_zero]

end OrderedFaces
end

theorem OMA.solution : OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1.H1 := by
  rintro d _ _ v hv (⟨r, hr, hd⟩ | ⟨o, ho⟩)
  · exact OrderedFaces.regular hv hr hd
  · exact OrderedFaces.rightCorner hv o ho
