import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1
import Mathlib

/-!
Dissection of regular `d`-simplices into `(d + 1)!` barycentric orthoschemes (Coxeter)
and right-corner (orthogonal-vertex) `d`-simplices into `d!` altitude-foot orthoschemes (Schläfli),
in particular covering `3 ≤ d ≤ 5`.
-/

namespace OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H1

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension
open BigOperators

/-! ### Part 1: Regular `d`-simplices (Coxeter's `(d + 1)!` barycentric subdivision) -/

private lemma inner_sub_eq {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hdist : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r)
    (a b c : Fin (d + 1)) :
    inner ℝ (v a - v c) (v b - v c) =
      if a = c ∨ b = c then 0 else if a = b then r ^ 2 else r ^ 2 / 2 := by
  by_cases hac : a = c
  · subst hac; simp
  · by_cases hbc : b = c
    · subst hbc; simp
    · simp only [hac, hbc, or_self, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, real_inner_self_eq_norm_sq]
        rw [hdist a c hac]
      · simp only [hab, ↓reduceIte]
        have h1 : ‖v a - v c‖ = r := hdist a c hac
        have h2 : ‖v b - v c‖ = r := hdist b c hbc
        have h3 : ‖v a - v b‖ = r := hdist a b hab
        have hsq : ‖(v a - v c) - (v b - v c)‖ ^ 2 =
            ‖v a - v c‖ ^ 2 - 2 * inner ℝ (v a - v c) (v b - v c) + ‖v b - v c‖ ^ 2 :=
          norm_sub_sq_real (v a - v c) (v b - v c)
        have hsub : (v a - v c) - (v b - v c) = v a - v b := by abel
        rw [hsub, h1, h2, h3] at hsq
        linarith

private noncomputable def baryVert {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  (((j : ℕ) + 1 : ℝ)⁻¹) • ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j), v (σ m)

private lemma baryVert_sub_base {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 1)) :
    baryVert v σ j - v (σ 0) =
      (((j : ℕ) + 1 : ℝ)⁻¹) •
        ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j), (v (σ m) - v (σ 0)) := by
  unfold baryVert
  have hcard : (Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j)).card = (j : ℕ) + 1 := by
    have hset : Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j) = Finset.Iic j := by
      ext m; simp
    rw [hset, Fin.card_Iic]
  have hpos : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
    smul_smul, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hpos, one_smul]

private lemma baryVert_diff_eq {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) :
    baryVert v σ i.succ - baryVert v σ i.castSucc =
      (((i : ℕ) + 2 : ℝ)⁻¹) •
        ((v (σ i.succ) - v (σ 0)) -
          (((i : ℕ) + 1 : ℝ)⁻¹) •
            ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ i.castSucc),
              (v (σ m) - v (σ 0))) := by
  have hsub : baryVert v σ i.succ - baryVert v σ i.castSucc =
      (baryVert v σ i.succ - v (σ 0)) - (baryVert v σ i.castSucc - v (σ 0)) := by abel
  rw [hsub, baryVert_sub_base, baryVert_sub_base]
  have hsplit :
      Finset.univ.filter (fun m : Fin (d + 1) => m ≤ i.succ) =
        insert i.succ (Finset.univ.filter (fun m : Fin (d + 1) => m ≤ i.castSucc)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : i.succ ∉ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ i.castSucc) := by
    simp [Fin.le_def]
  rw [hsplit, Finset.sum_insert hnotmem]
  set S : EuclideanSpace ℝ (Fin d) :=
    ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ i.castSucc), (v (σ m) - v (σ 0))
  set u : EuclideanSpace ℝ (Fin d) := v (σ i.succ) - v (σ 0)
  have h1 : (((i : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (((i : ℕ) : ℝ) + 2) ≠ 0 := by positivity
  have h12 : (((i : ℕ) : ℝ) + 1 + 1) = ((i : ℕ) : ℝ) + 2 := by ring
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, h12]
  have hc : (((i : ℕ) : ℝ) + 2)⁻¹ - (((i : ℕ) : ℝ) + 1)⁻¹ =
      -((((i : ℕ) : ℝ) + 2)⁻¹ * (((i : ℕ) : ℝ) + 1)⁻¹) := by
    field_simp
    ring
  calc
    (((i : ℕ) : ℝ) + 2)⁻¹ • (u + S) - (((i : ℕ) : ℝ) + 1)⁻¹ • S
      = (((i : ℕ) : ℝ) + 2)⁻¹ • u +
          ((((i : ℕ) : ℝ) + 2)⁻¹ - (((i : ℕ) : ℝ) + 1)⁻¹) • S := by
        rw [smul_add, sub_smul]; abel
    _ = (((i : ℕ) : ℝ) + 2)⁻¹ • u +
          (-((((i : ℕ) : ℝ) + 2)⁻¹ * (((i : ℕ) : ℝ) + 1)⁻¹)) • S := by rw [hc]
    _ = (((i : ℕ) : ℝ) + 2)⁻¹ • (u - (((i : ℕ) : ℝ) + 1)⁻¹ • S) := by
        rw [neg_smul, ← sub_eq_add_neg, ← smul_smul, ← smul_sub]

private lemma baryVert_diff_inner_le {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hdist : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r)
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) (l : Fin (d + 1)) (hl : l ≤ i.castSucc) :
    inner ℝ (baryVert v σ i.succ - baryVert v σ i.castSucc) (v (σ l) - v (σ 0)) = 0 := by
  rw [baryVert_diff_eq]
  rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    sum_inner]
  by_cases hl0 : l = 0
  · subst hl0; simp
  · have hne_il : σ i.succ ≠ σ l := fun h => by
      have := σ.injective h
      have hval : (i.succ : ℕ) = (l : ℕ) := congr_arg Fin.val this
      have hle : (l : ℕ) ≤ (i.castSucc : ℕ) := hl
      simp at hval hle; omega
    have hne_i0 : σ i.succ ≠ σ 0 := fun h => by
      have := σ.injective h
      have hval : (i.succ : ℕ) = 0 := congr_arg Fin.val this
      simp at hval
    have hne_l0 : σ l ≠ σ 0 := fun h => hl0 (σ.injective h)
    have hfirst : inner ℝ (v (σ i.succ) - v (σ 0)) (v (σ l) - v (σ 0)) = r ^ 2 / 2 := by
      rw [inner_sub_eq v r hdist]
      simp [hne_i0, hne_l0, hne_il]
    set F := Finset.univ.filter (fun m : Fin (d + 1) => m ≤ i.castSucc)
    have h0mem : (0 : Fin (d + 1)) ∈ F := by simp [F]
    have hlmem : l ∈ F := by simp [F, hl]
    have hFcard : F.card = (i : ℕ) + 1 := by
      have hset : F = Finset.Iic i.castSucc := by ext m; simp [F]
      rw [hset, Fin.card_Iic, Fin.val_castSucc]
    have hsum : ∑ m ∈ F, inner ℝ (v (σ m) - v (σ 0)) (v (σ l) - v (σ 0)) =
        ((i : ℕ) + 1 : ℝ) * (r ^ 2 / 2) := by
      have hterm : ∀ m ∈ F, inner ℝ (v (σ m) - v (σ 0)) (v (σ l) - v (σ 0)) =
          (if m = 0 then (0 : ℝ) else r ^ 2 / 2) + (if m = l then r ^ 2 / 2 else 0) := by
        intro m _
        rw [inner_sub_eq v r hdist]
        by_cases hm0 : m = 0
        · subst hm0
          have h0l : (0 : Fin (d + 1)) ≠ l := Ne.symm hl0
          simp [h0l]
        · have hne_m0 : σ m ≠ σ 0 := fun h => hm0 (σ.injective h)
          by_cases hml : m = l
          · subst hml
            simp only [hne_m0, or_self, ↓reduceIte, hm0]
            ring
          · have hne_ml : σ m ≠ σ l := fun h => hml (σ.injective h)
            simp [hne_m0, hne_l0, hne_ml, hm0, hml]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hs1 : ∑ m ∈ F, (if m = 0 then (0 : ℝ) else r ^ 2 / 2) =
          ((F.card : ℝ) - 1) * (r ^ 2 / 2) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        have hfilt : F.filter (fun m => m ≠ 0) = F.erase 0 := by
          ext m; simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem h0mem]
        have hpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨0, h0mem⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      have hs2 : ∑ m ∈ F, (if m = l then r ^ 2 / 2 else (0 : ℝ)) = r ^ 2 / 2 := by
        simp [hlmem]
      rw [hs1, hs2, hFcard]
      push_cast
      ring
    rw [hfirst, hsum]
    have hpos : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul, sub_self, mul_zero]

private lemma baryVert_diff_ne_zero {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hr : 0 < r) (hdist : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r)
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) :
    baryVert v σ i.succ - baryVert v σ i.castSucc ≠ 0 := by
  intro hzero
  have h0 : inner ℝ (baryVert v σ i.succ - baryVert v σ i.castSucc) (v (σ i.succ) - v (σ 0)) = 0 := by
    rw [hzero, inner_zero_left]
  rw [baryVert_diff_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, sum_inner] at h0
  have hne_i0 : σ i.succ ≠ σ 0 := fun h => by
    have := σ.injective h
    have hval : (i.succ : ℕ) = 0 := congr_arg Fin.val this
    simp at hval
  have hfirst : inner ℝ (v (σ i.succ) - v (σ 0)) (v (σ i.succ) - v (σ 0)) = r ^ 2 := by
    rw [inner_sub_eq v r hdist]
    simp [hne_i0]
  set F := Finset.univ.filter (fun m : Fin (d + 1) => m ≤ i.castSucc)
  have h0mem : (0 : Fin (d + 1)) ∈ F := by simp [F]
  have hFcard : F.card = (i : ℕ) + 1 := by
    have hset : F = Finset.Iic i.castSucc := by ext m; simp [F]
    rw [hset, Fin.card_Iic, Fin.val_castSucc]
  have hsum : ∑ m ∈ F, inner ℝ (v (σ m) - v (σ 0)) (v (σ i.succ) - v (σ 0)) =
      (i : ℝ) * (r ^ 2 / 2) := by
    have hterm : ∀ m ∈ F, inner ℝ (v (σ m) - v (σ 0)) (v (σ i.succ) - v (σ 0)) =
        if m = 0 then (0 : ℝ) else r ^ 2 / 2 := by
      intro m hm
      rw [inner_sub_eq v r hdist]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hne_m0 : σ m ≠ σ 0 := fun h => hm0 (σ.injective h)
        have hne_mi : σ m ≠ σ i.succ := fun h => by
          have := σ.injective h
          have hle : (m : ℕ) ≤ (i.castSucc : ℕ) := (Finset.mem_filter.mp hm).2
          have hval : (m : ℕ) = (i.succ : ℕ) := congr_arg Fin.val this
          simp at hle hval; omega
        simp [hne_m0, hne_i0, hne_mi, hm0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul]
    have hfilt : F.filter (fun m => m ≠ 0) = F.erase 0 := by ext m; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem h0mem, hFcard]
    simp
  rw [hfirst, hsum] at h0
  have hpos1 : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((i : ℕ) + 2 : ℝ) := by positivity
  have hmul : (((i : ℕ) + 2 : ℝ)⁻¹) ≠ 0 := inv_ne_zero hpos2.ne'
  rcases mul_eq_zero.mp h0 with h | h
  · exact hmul h
  · have hpos_r2 : (0 : ℝ) < r ^ 2 := sq_pos_of_pos hr
    have hmul_pos : 0 < ((i : ℕ) + 1 : ℝ) * (r ^ 2 - ((i : ℕ) + 1 : ℝ)⁻¹ * ((i : ℝ) * (r ^ 2 / 2))) := by
      have : ((i : ℕ) + 1 : ℝ) * (r ^ 2 - ((i : ℕ) + 1 : ℝ)⁻¹ * ((i : ℝ) * (r ^ 2 / 2))) =
          ((i : ℕ) + 2 : ℝ) * (r ^ 2 / 2) := by
        field_simp [hpos1.ne']
        ring
      rw [this]
      positivity
    rw [h, mul_zero] at hmul_pos
    exact lt_irrefl 0 hmul_pos

private lemma baryVert_isOrthoscheme {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hr : 0 < r) (hdist : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r)
    (σ : Equiv.Perm (Fin (d + 1))) :
    IsOrthoscheme (convexHull ℝ (Set.range (baryVert v σ))) := by
  refine ⟨baryVert v σ, fun i => baryVert_diff_ne_zero v r hr hdist σ i, ?_, rfl⟩
  have hlt : ∀ i j : Fin d, j < i →
      inner ℝ (baryVert v σ i.succ - baryVert v σ i.castSucc)
        (baryVert v σ j.succ - baryVert v σ j.castSucc) = 0 := by
    intro i j hji
    rw [baryVert_diff_eq v σ j, inner_smul_right, inner_sub_right, inner_smul_right, inner_sum]
    have hj1 : j.succ ≤ i.castSucc := by
      change (j.succ : ℕ) ≤ (i.castSucc : ℕ)
      have : (j : ℕ) < (i : ℕ) := hji
      simp; omega
    rw [baryVert_diff_inner_le v r hdist σ i j.succ hj1]
    have hsum0 : ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j.castSucc),
        inner ℝ (baryVert v σ i.succ - baryVert v σ i.castSucc) (v (σ m) - v (σ 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hmj : m ≤ j.castSucc := (Finset.mem_filter.mp hm).2
      have hmi : m ≤ i.castSucc := hmj.trans (le_trans (Fin.castSucc_le_succ j) hj1)
      exact baryVert_diff_inner_le v r hdist σ i m hmi
    rw [hsum0, mul_zero, sub_self, mul_zero]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · rw [real_inner_comm]
    exact hlt j i h
  · exact hlt i j h

private lemma baryVert_mem_convexHull {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 1)) :
    baryVert v σ j ∈ convexHull ℝ (Set.range v) := by
  set F := Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j)
  have hFcard : F.card = (j : ℕ) + 1 := by
    have hset : F = Finset.Iic j := by ext m; simp [F]
    rw [hset, Fin.card_Iic]
  have hmem : F.centerMass (fun _ => (1 : ℝ)) (fun m => v (σ m)) ∈
      convexHull ℝ (Set.range v) := by
    refine Convex.centerMass_mem (convex_convexHull ℝ (Set.range v)) ?_ ?_ ?_
    · intro m _; norm_num
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hFcard]; positivity
    · intro m _; exact subset_convexHull ℝ (Set.range v) ⟨σ m, rfl⟩
  have heq : F.centerMass (fun _ => (1 : ℝ)) (fun m => v (σ m)) = baryVert v σ j := by
    unfold Finset.centerMass baryVert
    simp [Finset.sum_const, hFcard, F]
  rwa [heq] at hmem

private lemma baryVert_inner_ge {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hdist : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r)
    (σ : Equiv.Perm (Fin (d + 1))) (a b : Fin (d + 1)) (hab : σ.symm a < σ.symm b)
    (j : Fin (d + 1)) :
    r ^ 2 / 2 ≤ inner ℝ (baryVert v σ j - v b) (v a - v b) := by
  have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
  set F := Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j)
  have hFcard : F.card = (j : ℕ) + 1 := by
    have hset : F = Finset.Iic j := by ext m; simp [F]
    rw [hset, Fin.card_Iic]
  have hpos : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) := by positivity
  have hsub : baryVert v σ j - v b =
      (((j : ℕ) + 1 : ℝ)⁻¹) • ∑ m ∈ F, (v (σ m) - v b) := by
    unfold baryVert
    rw [Finset.sum_sub_distrib, Finset.sum_const, hFcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      smul_smul, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hsub, inner_smul_left, RCLike.conj_to_real, sum_inner]
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  have hterm : ∀ m ∈ F, inner ℝ (v (σ m) - v b) (v a - v b) =
      r ^ 2 / 2 + (if m = σ.symm a then r ^ 2 / 2 else 0) -
        (if m = σ.symm b then r ^ 2 / 2 else 0) := by
    intro m _
    rw [inner_sub_eq v r hdist]
    by_cases hmb : m = σ.symm b
    · subst hmb
      have hba : σ.symm b ≠ σ.symm a := ne_of_gt hab
      simp [hba]
    · have hne_mb : σ m ≠ b := fun h => hmb (by rw [← h, Equiv.symm_apply_apply])
      by_cases hma : m = σ.symm a
      · subst hma
        simp only [Equiv.apply_symm_apply, hne, or_self, ↓reduceIte, hmb]
        ring
      · have hne_ma : σ m ≠ a := fun h => hma (by rw [← h, Equiv.symm_apply_apply])
        simp [hne_mb, hne, hne_ma, hma, hmb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, hFcard, nsmul_eq_mul]
  have hite_a : ∑ m ∈ F, (if m = σ.symm a then r ^ 2 / 2 else (0 : ℝ)) =
      if σ.symm a ∈ F then r ^ 2 / 2 else 0 := by simp
  have hite_b : ∑ m ∈ F, (if m = σ.symm b then r ^ 2 / 2 else (0 : ℝ)) =
      if σ.symm b ∈ F then r ^ 2 / 2 else 0 := by simp
  rw [hite_a, hite_b]
  have hmono : σ.symm b ∈ F → σ.symm a ∈ F := by
    intro hb
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (le_of_lt hab).trans hb
  by_cases hb : σ.symm b ∈ F
  · have ha : σ.symm a ∈ F := hmono hb
    simp [ha, hb]
    linarith
  · by_cases ha : σ.symm a ∈ F
    · simp [ha, hb]
      nlinarith [sq_nonneg r]
    · simp [ha, hb]
      linarith

private lemma mem_barySimplex_of_antitone {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (c : Fin (d + 1) → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hcsum : ∑ i, c i = 1) (hant : Antitone (fun i => c (σ i))) :
    ∑ i, c i • v i ∈ convexHull ℝ (Set.range (baryVert v σ)) := by
  let μ : Fin (d + 1) → ℝ := fun j =>
    if h : (j : ℕ) < d then
      (((j : ℕ) + 1 : ℝ)) * (c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩))
    else
      (((d : ℕ) + 1 : ℝ)) * c (σ j)
  have hμ0 : ∀ j, 0 ≤ μ j := by
    intro j
    dsimp [μ]
    split_ifs with h
    · apply mul_nonneg (by positivity)
      have hle : j ≤ ⟨(j : ℕ) + 1, by omega⟩ := by
        change (j : ℕ) ≤ (j : ℕ) + 1; omega
      linarith [hant hle]
    · exact mul_nonneg (by positivity) (hc0 _)
  have htel_m : ∀ m : Fin (d + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => m ≤ j),
        (if h : (j : ℕ) < d then c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩) else c (σ j)) =
      c (σ m) := by
    intro m
    have htel : ∀ k : ℕ, (hk : k ≤ d) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => d - k ≤ (j : ℕ)),
          (if h : (j : ℕ) < d then c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩) else c (σ j)) =
        c (σ ⟨d - k, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hf : Finset.univ.filter (fun j : Fin (d + 1) => d - 0 ≤ (j : ℕ)) =
            {⟨d, by omega⟩} := by
          ext j; simp [Fin.ext_iff]; omega
        rw [hf, Finset.sum_singleton]; simp
      | succ k ih =>
        intro hk
        have hlt : d - (k + 1) < d := by omega
        set a : Fin (d + 1) := ⟨d - (k + 1), by omega⟩
        have hsplit : Finset.univ.filter (fun j : Fin (d + 1) => d - (k + 1) ≤ (j : ℕ)) =
            insert a (Finset.univ.filter (fun j : Fin (d + 1) => d - k ≤ (j : ℕ))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, a]
          omega
        have hnot : a ∉ Finset.univ.filter (fun j : Fin (d + 1) => d - k ≤ (j : ℕ)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]; omega
        rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
        simp only [a, hlt, ↓reduceDIte]
        have heq_idx : (⟨d - (k + 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨d - k, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [heq_idx]; ring
    have hm_le : (m : ℕ) ≤ d := Nat.lt_succ_iff.mp m.isLt
    have hspec := htel (d - (m : ℕ)) (Nat.sub_le d m)
    have hdm : d - (d - (m : ℕ)) = (m : ℕ) := Nat.sub_sub_self hm_le
    have hfin : (⟨d - (d - (m : ℕ)), by omega⟩ : Fin (d + 1)) = m := by ext; exact hdm
    have hfilt : Finset.univ.filter (fun j : Fin (d + 1) => m ≤ j) =
        Finset.univ.filter (fun j : Fin (d + 1) => d - (d - (m : ℕ)) ≤ (j : ℕ)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdm, Fin.le_def]
    rw [hfilt, hspec, hfin]
  have hcomb : ∑ j : Fin (d + 1), μ j • baryVert v σ j = ∑ m : Fin (d + 1), c (σ m) • v (σ m) := by
    have hstep : ∀ j : Fin (d + 1), μ j • baryVert v σ j =
        (if h : (j : ℕ) < d then (c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩)) else c (σ j)) •
          ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j), v (σ m) := by
      intro j
      dsimp [μ, baryVert]
      split_ifs with h
      · rw [smul_smul]; congr 1
        have hpos : (((j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
      · have hjd : (j : ℕ) = d := by omega
        rw [hjd, smul_smul]; congr 1
        have hpos : ((d : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
    rw [Finset.sum_congr rfl (fun j _ => hstep j)]
    simp_rw [Finset.smul_sum]
    have hswap :
        ∑ j : Fin (d + 1),
          ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j),
            (if h : (j : ℕ) < d then c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩) else c (σ j)) •
              v (σ m) =
        ∑ m : Fin (d + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => m ≤ j),
            (if h : (j : ℕ) < d then c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩) else c (σ j))) •
              v (σ m) := by
      simp only [Finset.sum_smul, Finset.sum_filter, ite_smul, zero_smul]
      exact Finset.sum_comm
    rw [hswap]
    exact Finset.sum_congr rfl (fun m _ => by rw [htel_m m])
  have hμsum : ∑ j : Fin (d + 1), μ j = 1 := by
    have h1 : ∀ j : Fin (d + 1), μ j =
        ∑ _m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j),
          (if h : (j : ℕ) < d then c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩) else c (σ j)) := by
      intro j
      have hcard : (Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j)).card = (j : ℕ) + 1 := by
        have hset : Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j) = Finset.Iic j := by
          ext m; simp
        rw [hset, Fin.card_Iic]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      dsimp [μ]
      split_ifs with h
      · push_cast; ring
      · have hjd : (j : ℕ) = d := by omega
        rw [hjd]; push_cast; ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j)]
    have hcomm_sum :
        ∑ j : Fin (d + 1), ∑ _m ∈ Finset.univ.filter (fun m : Fin (d + 1) => m ≤ j),
          (if h : (j : ℕ) < d then c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩) else c (σ j)) =
        ∑ m : Fin (d + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => m ≤ j),
          (if h : (j : ℕ) < d then c (σ j) - c (σ ⟨(j : ℕ) + 1, by omega⟩) else c (σ j)) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hcomm_sum, Finset.sum_congr rfl (fun m _ => htel_m m), Equiv.sum_comp σ c]
    exact hcsum
  have hmem := Convex.sum_mem (convex_convexHull ℝ (Set.range (baryVert v σ)))
    (fun j _ => hμ0 j) hμsum (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
  rw [hcomb, Equiv.sum_comp σ (fun i => c i • v i)] at hmem
  exact hmem

private lemma exists_perm_disagreement {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (hne : σ₁ ≠ σ₂) :
    ∃ a b : Fin n, σ₁.symm a < σ₁.symm b ∧ σ₂.symm b < σ₂.symm a := by
  by_contra h
  push Not at h
  let f : Equiv.Perm (Fin n) := σ₁.trans σ₂.symm
  have hmono : StrictMono f := by
    intro x y hxy
    have hne' : f x ≠ f y := fun heq => (ne_of_lt hxy) (f.injective heq)
    have hle := h (σ₁ x) (σ₁ y) (by simpa using hxy)
    exact lt_of_le_of_ne hle hne'
  have hge : ∀ k : ℕ, (hk : k < n) → k ≤ (f ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hmono (by simp [Fin.lt_def])
      have hprev := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
  have hsum_eq : ∑ x : Fin n, (x : ℕ) = ∑ x : Fin n, (f x : ℕ) :=
    (Equiv.sum_comp f (fun x : Fin n => (x : ℕ))).symm
  have hid : ∀ x : Fin n, f x = x := by
    have hval := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun x : Fin n => (x : ℕ))
      (g := fun x : Fin n => (f x : ℕ))
      (fun x _ => hge x.1 x.2)).mp hsum_eq
    intro x
    exact Fin.ext (hval x (Finset.mem_univ x)).symm
  apply hne
  apply Equiv.ext
  intro x
  have := congr_arg σ₂ (hid x)
  simpa [f] using this

private lemma disjoint_interiors_of_halfspace {d : ℕ}
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0) (c : ℝ)
    (h1 : S₁ ⊆ {x | c ≤ inner ℝ (x - p) u})
    (h2 : S₂ ⊆ {x | inner ℝ (x - p) u ≤ c}) :
    Disjoint (interior S₁) (interior S₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hopen : IsOpen (interior S₁ ∩ interior S₂) := isOpen_interior.inter isOpen_interior
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx1, hx2⟩
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let δ : ℝ := ε / (2 * ‖u‖)
  have hδpos : 0 < δ := by positivity
  let y : EuclideanSpace ℝ (Fin d) := x + δ • u
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = δ • u := by dsimp [y]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hδpos.le]
    dsimp [δ]
    have : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [hunorm.ne']
    linarith
  have hy_mem := hball hy_ball
  have hx_ge : c ≤ inner ℝ (x - p) u := h1 (interior_subset hx1)
  have hy_le : inner ℝ (y - p) u ≤ c := h2 (interior_subset hy_mem.2)
  have hinc : inner ℝ (y - p) u = inner ℝ (x - p) u + δ * ‖u‖ ^ 2 := by
    have hsub : y - p = (x - p) + δ • u := by dsimp [y]; abel
    rw [hsub, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hpos_du : 0 < δ * ‖u‖ ^ 2 := by positivity
  linarith

private lemma convex_halfspace_ge {d : ℕ} (p u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | c ≤ inner ℝ (x - p) u} := by
  intro x hx y hy α β hα hβ hαβ
  dsimp at hx hy ⊢
  have hlin : α • x + β • y - p = α • (x - p) + β • (y - p) := by
    calc
      α • x + β • y - p = α • x + β • y - (α + β) • p := by rw [hαβ, one_smul]
      _ = α • (x - p) + β • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left hx hα
  have h2 := mul_le_mul_of_nonneg_left hy hβ
  have h3 : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
  linarith

private lemma convex_halfspace_le {d : ℕ} (p u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | inner ℝ (x - p) u ≤ c} := by
  intro x hx y hy α β hα hβ hαβ
  dsimp at hx hy ⊢
  have hlin : α • x + β • y - p = α • (x - p) + β • (y - p) := by
    calc
      α • x + β • y - p = α • x + β • y - (α + β) • p := by rw [hαβ, one_smul]
      _ = α • (x - p) + β • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left hx hα
  have h2 := mul_le_mul_of_nonneg_left hy hβ
  have h3 : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
  linarith

private lemma regular_dissection {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (hr : 0 < r) (hdist : ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) :
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  let k := Fintype.card (Equiv.Perm (Fin (d + 1)))
  let e : Fin k ≃ Equiv.Perm (Fin (d + 1)) := (Fintype.equivFin (Equiv.Perm (Fin (d + 1)))).symm
  refine ⟨k, fun i => convexHull ℝ (Set.range (baryVert v (e i))), ?_, ?_, ?_⟩
  · intro i
    exact baryVert_isOrthoscheme v r hr hdist (e i)
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun i => ?_
      refine convexHull_min ?_ (convex_convexHull ℝ (Set.range v))
      rintro _ ⟨j, rfl⟩
      exact baryVert_mem_convexHull v (e i) j
    · intro x hx
      rw [convexHull_range_eq_exists_affineCombination] at hx
      rcases hx with ⟨s, w, hw0, hwsum, rfl⟩
      let c : Fin (d + 1) → ℝ := fun i => if i ∈ s then w i else 0
      have hc0 : ∀ i, 0 ≤ c i := fun i => by
        dsimp [c]; split_ifs with h
        · exact hw0 i h
        · exact le_rfl
      have hcsum : ∑ i, c i = 1 := by
        dsimp [c]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact hwsum
      have hx_eq : s.affineCombination ℝ v w = ∑ i, c i • v i := by
        rw [Finset.affineCombination_eq_linear_combination s v w hwsum]
        dsimp [c]
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · apply Finset.sum_congr rfl
          intro i hi; simp [hi]
        · intro i _ hi; simp [hi]
      let τ := Tuple.sort (fun i => -c i)
      have hτ : Antitone (fun i => c (τ i)) := fun a b hab => by
        have h := Tuple.monotone_sort (fun m => -c m) hab
        dsimp [τ] at h ⊢
        linarith
      refine Set.mem_iUnion.mpr ⟨e.symm τ, ?_⟩
      rw [Equiv.apply_symm_apply, hx_eq]
      exact mem_barySimplex_of_antitone v τ c hc0 hcsum hτ
  · intro i j hij
    have hne_perm : e i ≠ e j := fun h => hij (e.injective h)
    obtain ⟨a, b, hab1, hab2⟩ := exists_perm_disagreement (e i) (e j) hne_perm
    have hne_ab : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab1
    have hu : v a - v b ≠ 0 := by
      intro h0
      have := hdist a b hne_ab
      rw [h0, norm_zero] at this
      linarith
    refine disjoint_interiors_of_halfspace _ _ (v b) (v a - v b) hu (r ^ 2 / 2) ?_ ?_
    · refine convexHull_min ?_ (convex_halfspace_ge (v b) (v a - v b) (r ^ 2 / 2))
      rintro _ ⟨m, rfl⟩
      exact baryVert_inner_ge v r hdist (e i) a b hab1 m
    · refine convexHull_min ?_ (convex_halfspace_le (v b) (v a - v b) (r ^ 2 / 2))
      rintro _ ⟨m, rfl⟩
      have hba := baryVert_inner_ge v r hdist (e j) b a hab2 m
      have hrel : inner ℝ (baryVert v (e j) m - v b) (v a - v b) +
          inner ℝ (baryVert v (e j) m - v a) (v b - v a) = r ^ 2 := by
        have h1 : baryVert v (e j) m - v a = (baryVert v (e j) m - v b) - (v a - v b) := by abel
        have h2 : v b - v a = -(v a - v b) := by abel
        have h3 : inner ℝ (baryVert v (e j) m - v a) (v b - v a) =
            -(inner ℝ (baryVert v (e j) m - v b) (v a - v b) -
              inner ℝ (v a - v b) (v a - v b)) := by
          rw [h1, h2, inner_neg_right, inner_sub_left]
        rw [h3, real_inner_self_eq_norm_sq, hdist a b hne_ab]
        ring
      change inner ℝ (baryVert v (e j) m - v b) (v a - v b) ≤ r ^ 2 / 2
      linarith

/-! ### Part 2: Right-corner `d`-simplices (Schläfli's `d!` altitude-foot subdivision) -/

private noncomputable def legWeight {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin (d + 1)) (m : Fin d) : ℝ :=
  (‖v (i₀.succAbove m) - v i₀‖ ^ 2)⁻¹

private noncomputable def sufWeight {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) (k : Fin d) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ σ.symm m), legWeight v i₀ m

private noncomputable def altFoot {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (sufWeight v i₀ σ k)⁻¹ •
    ∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ σ.symm m),
      legWeight v i₀ m • (v (i₀.succAbove m) - v i₀)

private noncomputable def rcVert {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) (j : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  Fin.cases (v i₀) (fun k => v i₀ + altFoot v i₀ σ k) j

private lemma legWeight_pos {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i₀ : Fin (d + 1)) (m : Fin d) :
    0 < legWeight v i₀ m := by
  unfold legWeight
  have hne : v (i₀.succAbove m) - v i₀ ≠ 0 :=
    sub_ne_zero.mpr (fun h => i₀.succAbove_ne m (hv.injective h))
  have hn : 0 < ‖v (i₀.succAbove m) - v i₀‖ := norm_pos_iff.mpr hne
  positivity

private lemma sufWeight_pos {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    0 < sufWeight v i₀ σ k := by
  unfold sufWeight
  refine Finset.sum_pos (fun m _ => legWeight_pos v hv i₀ m) ?_
  refine ⟨σ k, ?_⟩
  simp

private lemma altFoot_inner_leg {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i₀ : Fin (d + 1))
    (horth : ∀ j k : Fin (d + 1), j ≠ i₀ → k ≠ i₀ → j ≠ k →
      inner ℝ (v j - v i₀) (v k - v i₀) = 0)
    (σ : Equiv.Perm (Fin d)) (k m : Fin d) :
    inner ℝ (altFoot v i₀ σ k) (v (i₀.succAbove m) - v i₀) =
      if k ≤ σ.symm m then (sufWeight v i₀ σ k)⁻¹ else 0 := by
  unfold altFoot
  rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
  have hterm : ∀ l : Fin d,
      inner ℝ (legWeight v i₀ l • (v (i₀.succAbove l) - v i₀)) (v (i₀.succAbove m) - v i₀) =
        if l = m then (1 : ℝ) else 0 := by
    intro l
    rw [inner_smul_left, RCLike.conj_to_real]
    by_cases hlm : l = m
    · subst hlm
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, legWeight]
      have hne : v (i₀.succAbove l) - v i₀ ≠ 0 :=
        sub_ne_zero.mpr (fun h => i₀.succAbove_ne l (hv.injective h))
      have hpos : ‖v (i₀.succAbove l) - v i₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
      exact inv_mul_cancel₀ hpos
    · simp only [hlm, ↓reduceIte]
      have h0 := horth (i₀.succAbove l) (i₀.succAbove m) (i₀.succAbove_ne l) (i₀.succAbove_ne m)
        (fun h => hlm (i₀.succAbove_right_injective h))
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl (fun l _ => hterm l)]
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> ring

private lemma altFoot_inner_le {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i₀ : Fin (d + 1))
    (horth : ∀ j k : Fin (d + 1), j ≠ i₀ → k ≠ i₀ → j ≠ k →
      inner ℝ (v j - v i₀) (v k - v i₀) = 0)
    (σ : Equiv.Perm (Fin d)) (p q : Fin d) (hpq : p ≤ q) :
    inner ℝ (altFoot v i₀ σ p) (altFoot v i₀ σ q) = (sufWeight v i₀ σ p)⁻¹ := by
  conv_rhs => rw [← one_mul ((sufWeight v i₀ σ p)⁻¹)]
  nth_rw 2 [altFoot]
  rw [inner_smul_right, inner_sum]
  have hterm : ∀ m ∈ Finset.univ.filter (fun m : Fin d => q ≤ σ.symm m),
      inner ℝ (altFoot v i₀ σ p) (legWeight v i₀ m • (v (i₀.succAbove m) - v i₀)) =
        legWeight v i₀ m * (sufWeight v i₀ σ p)⁻¹ := by
    intro m hm
    have hqm : q ≤ σ.symm m := (Finset.mem_filter.mp hm).2
    have hpm : p ≤ σ.symm m := hpq.trans hqm
    rw [inner_smul_right, altFoot_inner_leg v hv i₀ horth σ p m, if_pos hpm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  change (sufWeight v i₀ σ q)⁻¹ * (sufWeight v i₀ σ q * (sufWeight v i₀ σ p)⁻¹) = _
  rw [← mul_assoc, inv_mul_cancel₀ (sufWeight_pos v hv i₀ σ q).ne']

private lemma sufWeight_strictAnti {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin d))
    (p q : Fin d) (hpq : p < q) :
    sufWeight v i₀ σ q < sufWeight v i₀ σ p := by
  unfold sufWeight
  refine Finset.sum_lt_sum_of_subset ?_ (i := σ p) ?_ ?_ (legWeight_pos v hv i₀ (σ p)) ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact (le_of_lt hpq).trans hm
  · simp
  · simp [not_le.mpr hpq]
  · intro m _ _; exact (legWeight_pos v hv i₀ m).le

private lemma rcVert_isOrthoscheme {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i₀ : Fin (d + 1))
    (horth : ∀ j k : Fin (d + 1), j ≠ i₀ → k ≠ i₀ → j ≠ k →
      inner ℝ (v j - v i₀) (v k - v i₀) = 0)
    (σ : Equiv.Perm (Fin d)) :
    IsOrthoscheme (convexHull ℝ (Set.range (rcVert v i₀ σ))) := by
  have hdiff : ∀ i : Fin d,
      rcVert v i₀ σ i.succ - rcVert v i₀ σ i.castSucc =
        if h : (i : ℕ) = 0 then altFoot v i₀ σ i
        else altFoot v i₀ σ i - altFoot v i₀ σ ⟨(i : ℕ) - 1, by omega⟩ := by
    intro i
    have hs : rcVert v i₀ σ i.succ = v i₀ + altFoot v i₀ σ i := by
      simp [rcVert]
    rw [hs]
    by_cases h0 : (i : ℕ) = 0
    · have hcs : i.castSucc = 0 := by ext; simpa using h0
      rw [hcs, dif_pos h0]
      simp [rcVert]
    · set p : Fin d := ⟨(i : ℕ) - 1, by omega⟩
      have hcs : i.castSucc = p.succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ, p]; omega
      rw [hcs, dif_neg h0]
      simp only [rcVert, Fin.cases_succ]
      abel
  refine ⟨rcVert v i₀ σ, ?_, ?_, rfl⟩
  · intro i
    rw [hdiff i]
    split_ifs with h0
    · intro hz
      have hnorm : inner ℝ (altFoot v i₀ σ i) (altFoot v i₀ σ i) = 0 := by rw [hz, inner_zero_left]
      rw [altFoot_inner_le v hv i₀ horth σ i i le_rfl] at hnorm
      exact (inv_pos.mpr (sufWeight_pos v hv i₀ σ i)).ne' hnorm
    · intro hz
      set p : Fin d := ⟨(i : ℕ) - 1, by omega⟩
      have hpi : p < i := by simp only [Fin.lt_def, p]; omega
      have hnorm : inner ℝ (altFoot v i₀ σ i - altFoot v i₀ σ p)
          (altFoot v i₀ σ i - altFoot v i₀ σ p) = 0 := by rw [hz, inner_zero_left]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        altFoot_inner_le v hv i₀ horth σ i i le_rfl,
        altFoot_inner_le v hv i₀ horth σ p p le_rfl,
        altFoot_inner_le v hv i₀ horth σ p i hpi.le,
        real_inner_comm (altFoot v i₀ σ p) (altFoot v i₀ σ i),
        altFoot_inner_le v hv i₀ horth σ p i hpi.le] at hnorm
      have hlt : (sufWeight v i₀ σ p)⁻¹ < (sufWeight v i₀ σ i)⁻¹ :=
        inv_strictAnti₀ (sufWeight_pos v hv i₀ σ i) (sufWeight_strictAnti v hv i₀ σ p i hpi)
      linarith
  · have hlt_inner : ∀ i j : Fin d, i < j →
        inner ℝ (rcVert v i₀ σ i.succ - rcVert v i₀ σ i.castSucc)
          (rcVert v i₀ σ j.succ - rcVert v i₀ σ j.castSucc) = 0 := by
      intro i j hij
      have hj0 : (j : ℕ) ≠ 0 := by
        have : (i : ℕ) < (j : ℕ) := hij
        omega
      set q : Fin d := ⟨(j : ℕ) - 1, by omega⟩
      have hiq : i ≤ q := by
        change (i : ℕ) ≤ (j : ℕ) - 1
        have : (i : ℕ) < (j : ℕ) := hij
        omega
      have hqj : q ≤ j := by change (j : ℕ) - 1 ≤ (j : ℕ); omega
      rw [hdiff i, hdiff j, dif_neg hj0]
      split_ifs with hi0
      · rw [inner_sub_right,
          altFoot_inner_le v hv i₀ horth σ i j hij.le,
          altFoot_inner_le v hv i₀ horth σ i q hiq, sub_self]
      · set p : Fin d := ⟨(i : ℕ) - 1, by omega⟩
        have hpi : p ≤ i := by change (i : ℕ) - 1 ≤ (i : ℕ); omega
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          altFoot_inner_le v hv i₀ horth σ i j hij.le,
          altFoot_inner_le v hv i₀ horth σ i q hiq,
          altFoot_inner_le v hv i₀ horth σ p j (hpi.trans hij.le),
          altFoot_inner_le v hv i₀ horth σ p q (hpi.trans hiq)]
        ring
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt_inner i j h
    · rw [real_inner_comm]; exact hlt_inner j i h

private lemma rcVert_mem_convexHull {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i₀ : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) (j : Fin (d + 1)) :
    rcVert v i₀ σ j ∈ convexHull ℝ (Set.range v) := by
  refine Fin.cases ?_ ?_ j
  · simp only [rcVert, Fin.cases_zero]
    exact subset_convexHull ℝ (Set.range v) ⟨i₀, rfl⟩
  · intro k
    simp only [rcVert, Fin.cases_succ]
    set F := Finset.univ.filter (fun m : Fin d => k ≤ σ.symm m)
    have hWpos : 0 < sufWeight v i₀ σ k := sufWeight_pos v hv i₀ σ k
    have hmem : F.centerMass (legWeight v i₀) (fun m => v (i₀.succAbove m)) ∈
        convexHull ℝ (Set.range v) := by
      refine Convex.centerMass_mem (convex_convexHull ℝ (Set.range v)) ?_ ?_ ?_
      · intro m _; exact (legWeight_pos v hv i₀ m).le
      · exact hWpos
      · intro m _; exact subset_convexHull ℝ (Set.range v) ⟨i₀.succAbove m, rfl⟩
    have heq : F.centerMass (legWeight v i₀) (fun m => v (i₀.succAbove m)) =
        v i₀ + altFoot v i₀ σ k := by
      unfold Finset.centerMass altFoot
      have hW : sufWeight v i₀ σ k = ∑ m ∈ F, legWeight v i₀ m := rfl
      rw [hW]
      have hWne : (∑ m ∈ F, legWeight v i₀ m) ≠ 0 := hWpos.ne'
      have hsub : ∑ m ∈ F, legWeight v i₀ m • (v (i₀.succAbove m) - v i₀) =
          (∑ m ∈ F, legWeight v i₀ m • v (i₀.succAbove m)) - (∑ m ∈ F, legWeight v i₀ m) • v i₀ := by
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      change (∑ m ∈ F, legWeight v i₀ m)⁻¹ • ∑ m ∈ F, legWeight v i₀ m • v (i₀.succAbove m) =
        v i₀ + (∑ m ∈ F, legWeight v i₀ m)⁻¹ • ∑ m ∈ F, legWeight v i₀ m • (v (i₀.succAbove m) - v i₀)
      rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hWne, one_smul]
      abel
    rwa [heq] at hmem

private lemma right_corner_dissection {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v)
    (i₀ : Fin (d + 1))
    (horth : ∀ j k : Fin (d + 1), j ≠ i₀ → k ≠ i₀ → j ≠ k →
      inner ℝ (v j - v i₀) (v k - v i₀) = 0) :
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  let k := Fintype.card (Equiv.Perm (Fin d))
  let e : Fin k ≃ Equiv.Perm (Fin d) := (Fintype.equivFin (Equiv.Perm (Fin d))).symm
  refine ⟨k, fun i => convexHull ℝ (Set.range (rcVert v i₀ (e i))), ?_, ?_, ?_⟩
  · intro i
    exact rcVert_isOrthoscheme v hv i₀ horth (e i)
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun i => ?_
      refine convexHull_min ?_ (convex_convexHull ℝ (Set.range v))
      rintro _ ⟨j, rfl⟩
      exact rcVert_mem_convexHull v hv i₀ (e i) j
    · intro x hx
      rw [convexHull_range_eq_exists_affineCombination] at hx
      rcases hx with ⟨s, w, hw0, hwsum, rfl⟩
      let c : Fin (d + 1) → ℝ := fun i => if i ∈ s then w i else 0
      have hc0 : ∀ i, 0 ≤ c i := fun i => by
        dsimp [c]; split_ifs with h
        · exact hw0 i h
        · exact le_rfl
      have hcsum : ∑ i, c i = 1 := by
        dsimp [c]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact hwsum
      have hx_eq : s.affineCombination ℝ v w = ∑ i, c i • v i := by
        rw [Finset.affineCombination_eq_linear_combination s v w hwsum]
        dsimp [c]
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · apply Finset.sum_congr rfl; intro i hi; simp [hi]
        · intro i _ hi; simp [hi]
      -- Split ∑ c i • v i into c i₀ and the d legs via Fin.sum_univ_succAbove
      have hcsum_split : c i₀ + ∑ m : Fin d, c (i₀.succAbove m) = 1 := by
        rw [← Fin.sum_univ_succAbove (fun j => c j) i₀]; exact hcsum
      have hx_legs : ∑ i, c i • v i =
          v i₀ + ∑ m : Fin d, c (i₀.succAbove m) • (v (i₀.succAbove m) - v i₀) := by
        rw [Fin.sum_univ_succAbove (fun j => c j • v j) i₀]
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
        calc
          c i₀ • v i₀ + ∑ m : Fin d, c (i₀.succAbove m) • v (i₀.succAbove m)
            = (c i₀ + ∑ m : Fin d, c (i₀.succAbove m)) • v i₀ +
                ((∑ m : Fin d, c (i₀.succAbove m) • v (i₀.succAbove m)) -
                  (∑ m : Fin d, c (i₀.succAbove m)) • v i₀) := by
              rw [add_smul]; abel
          _ = v i₀ + ((∑ m : Fin d, c (i₀.succAbove m) • v (i₀.succAbove m)) -
                  (∑ m : Fin d, c (i₀.succAbove m)) • v i₀) := by
              rw [hcsum_split, one_smul]
      let z : Fin d → ℝ := fun m => ‖v (i₀.succAbove m) - v i₀‖ ^ 2 * c (i₀.succAbove m)
      have hz0 : ∀ m, 0 ≤ z m := fun m => mul_nonneg (sq_nonneg _) (hc0 _)
      let σ : Equiv.Perm (Fin d) := Tuple.sort z
      have hσ : Monotone (fun j => z (σ j)) := Tuple.monotone_sort z
      let δ : Fin d → ℝ := fun j =>
        if h : (j : ℕ) = 0 then z (σ j)
        else z (σ j) - z (σ ⟨(j : ℕ) - 1, by omega⟩)
      have hδ0 : ∀ j, 0 ≤ δ j := by
        intro j
        dsimp [δ]
        split_ifs with h
        · exact hz0 _
        · have hle : (⟨(j : ℕ) - 1, by omega⟩ : Fin d) ≤ j := by
            change (j : ℕ) - 1 ≤ (j : ℕ); omega
          linarith [hσ hle]
      have htel_δ : ∀ r : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin d => j ≤ r), δ j = z (σ r) := by
        intro r
        have hind : ∀ n : ℕ, (hn : n < d) →
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) ≤ n), δ j =
              z (σ ⟨n, hn⟩) := by
          intro n
          induction n with
          | zero =>
            intro hn
            have hf : Finset.univ.filter (fun j : Fin d => (j : ℕ) ≤ 0) = {⟨0, hn⟩} := by
              ext j; simp [Fin.ext_iff]
            rw [hf, Finset.sum_singleton]
            simp [δ]
          | succ n ih =>
            intro hn
            set a : Fin d := ⟨n + 1, hn⟩
            have hsplit : Finset.univ.filter (fun j : Fin d => (j : ℕ) ≤ n + 1) =
                insert a (Finset.univ.filter (fun j : Fin d => (j : ℕ) ≤ n)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, a]; omega
            have hnot : a ∉ Finset.univ.filter (fun j : Fin d => (j : ℕ) ≤ n) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]; omega
            rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
            dsimp [δ, a]
            ring
        have hspec := hind r.1 r.2
        have hfilt : Finset.univ.filter (fun j : Fin d => j ≤ r) =
            Finset.univ.filter (fun j : Fin d => (j : ℕ) ≤ r.1) := rfl
        rw [hfilt, hspec]
      let μ : Fin (d + 1) → ℝ := Fin.cases (c i₀) (fun j => δ j * sufWeight v i₀ σ j)
      have hμ0 : ∀ j, 0 ≤ μ j := by
        intro j
        refine Fin.cases ?_ ?_ j
        · simp only [μ, Fin.cases_zero]; exact hc0 i₀
        · intro k; simp only [μ, Fin.cases_succ]
          exact mul_nonneg (hδ0 k) (sufWeight_pos v hv i₀ σ k).le
      have hμ_tail_sum : ∑ k : Fin d, δ k * sufWeight v i₀ σ k =
          ∑ m : Fin d, c (i₀.succAbove m) := by
        simp_rw [sufWeight, Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        have h1 : ∑ k : Fin d, (if k ≤ σ.symm m then δ k * legWeight v i₀ m else 0) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin d => k ≤ σ.symm m), δ k) * legWeight v i₀ m := by
          rw [Finset.sum_mul, Finset.sum_filter]
        rw [h1, htel_δ (σ.symm m), Equiv.apply_symm_apply]
        dsimp [z, legWeight]
        have hne : v (i₀.succAbove m) - v i₀ ≠ 0 :=
          sub_ne_zero.mpr (fun h => i₀.succAbove_ne m (hv.injective h))
        have hpos : ‖v (i₀.succAbove m) - v i₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
        field_simp [hpos]
      have hμsum : ∑ j : Fin (d + 1), μ j = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [μ, Fin.cases_zero, Fin.cases_succ, hμ_tail_sum, hcsum_split]
      have hcomb : ∑ j : Fin (d + 1), μ j • rcVert v i₀ σ j = ∑ i, c i • v i := by
        rw [Fin.sum_univ_succ]
        simp only [μ, rcVert, Fin.cases_zero, Fin.cases_succ]
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        have hv0 : c i₀ • v i₀ + (∑ k : Fin d, δ k * sufWeight v i₀ σ k) • v i₀ = v i₀ := by
          rw [← add_smul, hμ_tail_sum, hcsum_split, one_smul]
        have hlegs : ∑ k : Fin d, (δ k * sufWeight v i₀ σ k) • altFoot v i₀ σ k =
            ∑ m : Fin d, c (i₀.succAbove m) • (v (i₀.succAbove m) - v i₀) := by
          have hstep : ∀ k : Fin d, (δ k * sufWeight v i₀ σ k) • altFoot v i₀ σ k =
              δ k • ∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ σ.symm m),
                legWeight v i₀ m • (v (i₀.succAbove m) - v i₀) := by
            intro k
            unfold altFoot
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ (sufWeight_pos v hv i₀ σ k).ne', mul_one]
          rw [Finset.sum_congr rfl (fun k _ => hstep k)]
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          have h1 : ∑ k : Fin d,
              (if k ≤ σ.symm m then (δ k * legWeight v i₀ m) • (v (i₀.succAbove m) - v i₀) else 0) =
              ((∑ k ∈ Finset.univ.filter (fun k : Fin d => k ≤ σ.symm m), δ k) * legWeight v i₀ m) •
                (v (i₀.succAbove m) - v i₀) := by
            rw [Finset.sum_mul, Finset.sum_smul, Finset.sum_filter]
          rw [h1, htel_δ (σ.symm m), Equiv.apply_symm_apply]
          congr 1
          dsimp [z, legWeight]
          have hne : v (i₀.succAbove m) - v i₀ ≠ 0 :=
            sub_ne_zero.mpr (fun h => i₀.succAbove_ne m (hv.injective h))
          have hpos : ‖v (i₀.succAbove m) - v i₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
          field_simp [hpos]
        rw [← add_assoc, hv0, hlegs, ← hx_legs]
      refine Set.mem_iUnion.mpr ⟨e.symm σ, ?_⟩
      rw [Equiv.apply_symm_apply, hx_eq, ← hcomb]
      exact Convex.sum_mem (convex_convexHull ℝ (Set.range (rcVert v i₀ σ)))
        (fun j _ => hμ0 j) hμsum (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
  · intro i j hij
    have hne_perm : e i ≠ e j := fun h => hij (e.injective h)
    obtain ⟨p, q, hpq1, hpq2⟩ := exists_perm_disagreement (e i) (e j) hne_perm
    have hne_pq : p ≠ q := fun h => by subst h; exact lt_irrefl _ hpq1
    let u : EuclideanSpace ℝ (Fin d) := (v (i₀.succAbove q) - v i₀) - (v (i₀.succAbove p) - v i₀)
    have hu : u ≠ 0 := by
      intro h0
      have hveq : v (i₀.succAbove q) = v (i₀.succAbove p) := by
        have : v (i₀.succAbove q) - v (i₀.succAbove p) = 0 := by
          have hs : v (i₀.succAbove q) - v (i₀.succAbove p) = u := by dsimp [u]; abel
          rw [hs, h0]
        exact sub_eq_zero.mp this
      exact hne_pq (i₀.succAbove_right_injective (hv.injective hveq)).symm
    refine disjoint_interiors_of_halfspace _ _ (v i₀) u hu 0 ?_ ?_
    · refine convexHull_min ?_ (convex_halfspace_ge (v i₀) u 0)
      rintro _ ⟨m, rfl⟩
      refine Fin.cases ?_ ?_ m
      · simp [rcVert]
      · intro l
        show 0 ≤ inner ℝ (rcVert v i₀ (e i) l.succ - v i₀) u
        simp only [rcVert, Fin.cases_succ, add_sub_cancel_left]
        dsimp only [u]
        rw [inner_sub_right, altFoot_inner_leg v hv i₀ horth (e i) l q,
          altFoot_inner_leg v hv i₀ horth (e i) l p]
        by_cases hlp : l ≤ (e i).symm p
        · have hlq : l ≤ (e i).symm q := hlp.trans hpq1.le
          simp [hlp, hlq]
        · by_cases hlq : l ≤ (e i).symm q
          · simp only [hlp, hlq, ↓reduceIte, sub_zero]
            exact (inv_pos.mpr (sufWeight_pos v hv i₀ (e i) l)).le
          · simp [hlp, hlq]
    · refine convexHull_min ?_ (convex_halfspace_le (v i₀) u 0)
      rintro _ ⟨m, rfl⟩
      refine Fin.cases ?_ ?_ m
      · simp [rcVert]
      · intro l
        show inner ℝ (rcVert v i₀ (e j) l.succ - v i₀) u ≤ 0
        simp only [rcVert, Fin.cases_succ, add_sub_cancel_left]
        dsimp only [u]
        rw [inner_sub_right, altFoot_inner_leg v hv i₀ horth (e j) l q,
          altFoot_inner_leg v hv i₀ horth (e j) l p]
        by_cases hlq : l ≤ (e j).symm q
        · have hlp : l ≤ (e j).symm p := hlq.trans hpq2.le
          simp [hlp, hlq]
        · by_cases hlp : l ≤ (e j).symm p
          · simp only [hlp, hlq, ↓reduceIte, zero_sub, neg_nonpos]
            exact (inv_pos.mpr (sufWeight_pos v hv i₀ (e j) l)).le
          · simp [hlp, hlq]

end OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1.H1 := by
  intro d hd3 _ v hv hspec
  rcases hspec with ⟨r, hr, hdist⟩ | ⟨i₀, horth⟩
  · exact OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H1.regular_dissection
      v r hr hdist
  · exact OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H1.right_corner_dissection
      v hv i₀ horth
