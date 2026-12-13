import OMAReductions.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1
import Mathlib

/-!
A vertex of a simple arrangement is encoded by the set of walls through it.
Off those walls the vertex has a definite sign vector. Thus each chamber
selects an induced subgraph of the exchange graph of d-element sets.

For a bounded chamber every deletion from a selected set extends to a
different selected set. We construct the other endpoint by following the
line of the retained walls to its first new contact. Without such a contact
a parallel ray from an interior point would stay in the open chamber.

This leaves a lower bound for the number of bounded regions and an aggregate
distance bound on finite sign tables. The latter only tests the deletion
condition, with no boundedness test or search over points in a chamber.
-/

namespace OMA.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1_H2_R1

open OMA.S_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement
open scoped Classical

variable {d n : ℕ}

private lemma ray_impossible {U : Set (E d)} (hb : Bornology.IsBounded U)
    (x v : E d) (hv : v ≠ 0) (hr : ∀ t : ℝ, 0 < t → x + t • v ∈ U) : False := by
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  have hp := norm_pos_iff.mpr hv
  let t := (|R| + ‖x‖ + 1) / ‖v‖
  have ht : 0 < t := by unfold t; positivity
  have h := norm_sub_le (x + t • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
    show t * ‖v‖ = |R| + ‖x‖ + 1 from div_mul_cancel₀ _ hp.ne'] at h
  linarith [hR _ (hr t ht), le_abs_self R]

/-- A ray with positive slack derivative at wall i meets a new wall
if it starts in the closed region and never exits through an active wall. -/
private lemma hit_wall (A : Arrangement d n) (σ : Fin n → Bool)
    (hb : A.IsBoundedCell σ) (x v : E d) (hx : x ∈ A.closedRegion σ)
    (i : Fin n) (hi : i ∈ A.through x)
    (hpos : 0 < (if σ i then (1 : ℝ) else -1) * inner ℝ (A.a i) v)
    (hzero : ∀ j ∈ (A.through x).erase i, inner ℝ (A.a j) v = 0) :
    ∃ y ∈ A.closedRegion σ, (A.through x).erase i ⊆ A.through y ∧
      i ∉ A.through y ∧ ∃ j ∈ A.through y, j ∉ A.through x := by
  let s (j : Fin n) := if σ j then (1 : ℝ) else -1
  let f (z : E d) (j : Fin n) := s j * (inner ℝ (A.a j) z - A.b j)
  let g (j : Fin n) := s j * inner ℝ (A.a j) v
  have aff (z : E d) (t : ℝ) (j : Fin n) :
      f (z + t • v) j = f z j + t * g j := by
    unfold f g
    rw [inner_add_right, inner_smul_right]
    ring
  have active (z : E d) (j : Fin n) : j ∈ A.through z ↔ f z j = 0 := by
    cases e : σ j <;> simp [Arrangement.through, f, s, e, sub_eq_zero]
    exact eq_comm
  have closed (z : E d) : z ∈ A.closedRegion σ ↔ ∀ j, 0 ≤ f z j := by
    unfold Arrangement.closedRegion
    apply forall_congr'
    intro j
    cases e : σ j <;> simp [f, s, e, sub_nonneg]
  have hn := (closed x).mp hx
  have hgi : 0 < g i := hpos
  have dec (j : Fin n) (hj : g j < 0) : j ∉ A.through x := by
    intro h
    by_cases he : j = i
    · subst j
      exact hj.not_ge hgi.le
    · exact hj.ne (by simp [g, hzero j (Finset.mem_erase.mpr ⟨he,h⟩)])
  let D := Finset.univ.filter fun j => g j < 0
  have hD : D.Nonempty := by
    by_contra h
    obtain ⟨⟨p,hp⟩,hbound⟩ := hb
    have hv : v ≠ 0 := by
      intro he
      simp [g, he] at hgi
    apply ray_impossible hbound p v hv
    intro t ht j
    have hg : 0 ≤ g j := le_of_not_gt fun hj =>
      h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    have hfp : 0 < f p j := by
      have := hp j
      cases e : σ j <;> simp [f, s, e, sub_pos] at this ⊢ <;> exact this
    have hft : 0 < f (p + t • v) j := by
      rw [aff]
      exact add_pos_of_pos_of_nonneg hfp (mul_nonneg ht.le hg)
    cases e : σ j <;> simp [f, s, e, sub_pos] at hft ⊢ <;> exact hft
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image D (fun j => f x j / (-g j)) hD
  have hgk : g k < 0 := (Finset.mem_filter.mp hk).2
  let t := f x k / (-g k)
  have ht : 0 < t := div_pos (lt_of_le_of_ne (hn k)
    (Ne.symm (mt (active x k).mpr (dec k hgk)))) (neg_pos.mpr hgk)
  refine ⟨x + t • v, (closed _).mpr ?_, ?_, ?_, k, ?_, dec k hgk⟩
  · intro j
    rw [aff]
    by_cases hj : g j < 0
    · have hm : t ≤ f x j / (-g j) :=
        hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
      linarith [(le_div_iff₀ (neg_pos.mpr hj)).mp hm]
    · exact add_nonneg (hn j) (mul_nonneg ht.le (le_of_not_gt hj))
  · intro j hj
    rw [active, aff, (active x j).mp (Finset.mem_of_mem_erase hj)]
    simp [g, hzero j hj]
  · rw [active, aff, (active x i).mp hi, zero_add]
    exact (mul_pos ht hgi).ne'
  · rw [active, aff]
    have he : t * (-g k) = f x k := div_mul_cancel₀ _ (neg_pos.mpr hgk).ne'
    linarith

private lemma exchange (A : Arrangement d n) (hs : A.Simple) (hn : d < n)
    (σ : Fin n → Bool) (hb : A.IsBoundedCell σ)
    (x : E d) (hx : x ∈ A.cellVertices σ) (i : Fin n) (hi : i ∈ A.through x) :
    ∃ y ∈ A.cellVertices σ, (A.through x).erase i ⊆ A.through y ∧ i ∉ A.through y := by
  have hc := hx.2
  have hlt : (A.through x).card < (Finset.univ : Finset (Fin n)).card := by
    simpa [hc] using hn
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let S := (A.through x).erase i
  have hS : S.card + 1 = d := (Finset.card_erase_add_one hi).trans hc
  have extend (k : Fin n) (hk : k ∉ A.through x) : (insert k S).card = d := by
    rw [Finset.card_insert_of_notMem (fun h => hk (Finset.mem_of_mem_erase h)), hS]
  obtain ⟨z,hz,_⟩ := hs.1 (insert j S) (extend j hj)
  have hzi : i ∉ A.through z := by
    intro h
    have he : z = x := (hs.1 _ hc).unique (by
      intro k hk
      by_cases e : k = i
      · exact e.symm ▸ h
      · exact hz (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hk⟩))) (Finset.Subset.refl _)
    exact hj (he ▸ hz (Finset.mem_insert_self j S))
  have mem (p : E d) (k : Fin n) :
      k ∈ A.through p ↔ inner ℝ (A.a k) p = A.b k := by simp [Arrangement.through]
  have hzv (k : Fin n) (hk : k ∈ S) : inner ℝ (A.a k) (z - x) = 0 := by
    rw [inner_sub_right, (mem z k).mp (hz (Finset.mem_insert_of_mem hk)),
      (mem x k).mp (Finset.mem_of_mem_erase hk), sub_self]
  let s := if σ i then (1 : ℝ) else -1
  have hne : s * inner ℝ (A.a i) (z - x) ≠ 0 := by
    refine mul_ne_zero (by unfold s; split <;> norm_num) ?_
    rw [inner_sub_right, (mem x i).mp hi]
    exact sub_ne_zero.mpr (mt (mem z i).mpr hzi)
  obtain ⟨v,hp,hv⟩ : ∃ v : E d, 0 < s * inner ℝ (A.a i) v ∧
      ∀ k ∈ S, inner ℝ (A.a k) v = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨-(z-x), ?_, fun k hk => by rw [inner_neg_right, hzv k hk, neg_zero]⟩
      rw [inner_neg_right, mul_neg]
      exact neg_pos.mpr h
    · exact ⟨z-x,h,hzv⟩
  obtain ⟨y,hy,hsub,hyoff,k,hk,hkx⟩ := hit_wall A σ hb x v hx.1 i hi hp hv
  refine ⟨y, ⟨hy, le_antisymm (hs.2 y) ?_⟩, hsub, hyoff⟩
  exact (extend k hkx).symm.le.trans (Finset.card_le_card (Finset.insert_subset hk hsub))

/-- Uniform path budgets transfer along a surjective graph homomorphism. -/
private lemma transport {X Y : Type} {G : SimpleGraph X} {F : SimpleGraph Y}
    (f : SimpleGraph.Hom G F) (hf : Function.Surjective f) (b : ℕ)
    (h : ∀ x y, ∃ w : G.Walk x y, w.length ≤ b) : F.diam ≤ b := by
  have he : F.ediam ≤ (b : ℕ∞) := by
    apply iSup_le
    intro u
    apply iSup_le
    intro v
    obtain ⟨x,rfl⟩ := hf u
    obtain ⟨y,rfl⟩ := hf v
    obtain ⟨w,hw⟩ := h x y
    apply (SimpleGraph.edist_le (w.map f)).trans
    rw [SimpleGraph.Walk.length_map]
    exact_mod_cast hw
  exact ENat.toNat_le_of_le_natCast he

/-- The chamber count needed in the denominator. -/
def H1 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → d + 3 ≤ n → ∀ A : Arrangement d n, A.Simple →
    (n - 1).choose d ≤ (Finset.univ.filter A.IsBoundedCell).card

/-- An aggregate path budget on realizable sign tables. Bits on the indexing
set S are ignored. For each compatible family, require an alternative extension
after every single deletion before charging any paths to the budget. -/
def H2 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → d + 3 ≤ n →
    ∀ sign : Finset (Fin n) → Fin n → Bool,
    (∃ (A : Arrangement d n) (p : Finset (Fin n) → E d), A.Simple ∧
      ∀ S : Finset (Fin n), S.card = d → A.through (p S) = S ∧
        ∀ i ∉ S, (sign S i = true ↔ A.b i < inner ℝ (A.a i) (p S))) →
    let V (σ : Fin n → Bool) := {S : Finset (Fin n) |
      S.card = d ∧ ∀ i ∉ S, σ i = sign S i}
    ∃ b : (Fin n → Bool) → ℕ, (∑ σ, b σ) ≤ d * (n - 1).choose d ∧
      ∀ σ, (∀ S ∈ V σ, ∀ i ∈ S, ∃ T ∈ V σ, S.erase i ⊆ T ∧ i ∉ T) →
        let G := SimpleGraph.fromRel fun S T : ↥(V σ) => (S.val ∩ T.val).card + 1 = d
        ∀ S T, ∃ w : G.Walk S T, w.length ≤ b σ

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1.H2 := by
  intro count budget d n hd hn A hs
  have hc : ∀ S : Finset (Fin n), ∃ x : E d, S.card = d → A.through x = S := by
    intro S
    by_cases h : S.card = d
    · obtain ⟨x,hx,_⟩ := hs.1 S h
      exact ⟨x,fun _ => (Finset.eq_of_subset_of_card_le hx ((hs.2 x).trans h.symm.le)).symm⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose p hp using hc
  let sign (S : Finset (Fin n)) (i : Fin n) := decide (A.b i < inner ℝ (A.a i) (p S))
  let V (σ : Fin n → Bool) := {S : Finset (Fin n) |
    S.card = d ∧ ∀ i ∉ S, σ i = sign S i}
  obtain ⟨b,hb,paths⟩ := budget d n hd hn sign
    ⟨A,p,hs,fun S h => ⟨hp S h,fun i _ => decide_eq_true_iff⟩⟩
  have recover (x : E d) (hx : (A.through x).card = d) : p (A.through x) = x :=
    (hs.1 _ hx).unique (hp _ hx).symm.subset (Finset.Subset.refl _)
  have valid (σ : Fin n → Bool) (S : Finset (Fin n)) (hS : S.card = d) :
      S ∈ V σ ↔ p S ∈ A.closedRegion σ := by
    have active (i : Fin n) : i ∈ S ↔ inner ℝ (A.a i) (p S) = A.b i := by
      have ht : i ∈ A.through (p S) ↔ inner ℝ (A.a i) (p S) = A.b i := by
        simp [Arrangement.through]
      rwa [hp S hS] at ht
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · rw [(active i).mp hi]
        split <;> exact le_rfl
      · rw [h.2 i hi]
        simp only [sign, decide_eq_true_eq]
        split
        · exact le_of_lt (by assumption)
        · exact le_of_not_gt (by assumption)
    · intro hz
      refine ⟨hS, fun i hi => ?_⟩
      have he := mt (active i).mpr hi
      have h := hz i
      apply Bool.eq_iff_iff.mpr
      rw [show sign S i = true ↔ _ from decide_eq_true_iff]
      split at h
      · exact iff_of_true (by assumption) (lt_of_le_of_ne h (Ne.symm he))
      · exact iff_of_false (by assumption) (not_lt.mpr h)
  have encode (σ : Fin n → Bool) (x : E d) (hx : x ∈ A.cellVertices σ) :
      A.through x ∈ V σ := by
    apply (valid σ _ hx.2).mpr
    rw [recover x hx.2]
    exact hx.1
  have decode (σ : Fin n → Bool) (S : Finset (Fin n)) (hS : S ∈ V σ) :
      p S ∈ A.cellVertices σ :=
    ⟨(valid σ S hS.1).mp hS, by rw [hp S hS.1]; exact hS.1⟩
  have local_bound (σ : Fin n → Bool) (hσ : A.IsBoundedCell σ) :
      A.cellDiam σ ≤ b σ := by
    have complete : ∀ S ∈ V σ, ∀ i ∈ S, ∃ T ∈ V σ, S.erase i ⊆ T ∧ i ∉ T := by
      intro S hS i hi
      have he := hp S hS.1
      obtain ⟨y,hy,hsub,hoff⟩ := exchange A hs (by omega) σ hσ
        (p S) (decode σ S hS) i (by rwa [he])
      rw [he] at hsub
      exact ⟨A.through y,encode σ y hy,hsub,hoff⟩
    let G := SimpleGraph.fromRel fun S T : ↥(V σ) => (S.val ∩ T.val).card + 1 = d
    let f : ↥(V σ) → ↥(A.cellVertices σ) := fun S => ⟨p S, decode σ S S.property⟩
    have inv (S : ↥(V σ)) : A.through (f S).val = S.val := hp S S.property.1
    have inj : Function.Injective f := by
      intro S T e
      apply Subtype.ext
      rw [← inv S, ← inv T, e]
    have sur : Function.Surjective f := fun x =>
      ⟨⟨A.through x,encode σ x x.property⟩, Subtype.ext (recover x x.property.2)⟩
    have adj : ∀ {S T}, G.Adj S T → (A.cellGraph σ).Adj (f S) (f T) := by
      intro S T h
      rw [Arrangement.cellGraph, SimpleGraph.fromRel_adj, inv, inv]
      unfold G at h
      rw [SimpleGraph.fromRel_adj] at h
      exact ⟨inj.ne h.1, h.2⟩
    exact transport (G := G) (F := A.cellGraph σ) ⟨f,adj⟩ sur (b σ) (paths σ complete)
  exact (Finset.sum_le_sum (fun σ hσ =>
    local_bound σ (Finset.mem_filter.mp hσ).2)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
        (hb.trans (Nat.mul_le_mul_left d (count d n hd hn A hs))))


end OMA.R_opg_average_diameter_of_a_bounded_cell_of_a_simple_arrangement_R1_H2_R1
