import OMAReductions.R_Erdos311_erdos_311_R1

/-!
Score each subset by the negative logarithm of its distance from one.
Since Real.log 0 = 0, exact representations get score zero, the same
as the empty set. Thus a positive score certifies a nonzero error.

The logarithm of the sum of exponentials at parameter N, divided by N,
exceeds the largest score by at most log 2. This constant loss lets us use
an additive estimate on a finite sum in place of tracking the optimizers.
Only an upper bound on each increment is needed. Summing forward from
zero controls a grid point from above, and summing to the next power of
two controls it from below. The grid has fixed size at each precision.
-/

namespace OMA.R_Erdos311_erdos_311_R1_H2_R2

open Finset Filter
open scoped Classical

/-- A common linear growth rate along powers of two. -/
def H1 : Prop :=
  let score (A : Finset ℕ) : ℝ :=
    -Real.log |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|
  let F (N : ℕ) := Real.log (∑ A ∈ (Icc 1 N).powerset,
    Real.exp ((N : ℝ) * score A)) / N
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
    |F (2 ^ j) - c * (2 : ℝ) ^ j| ≤ δ * (2 : ℝ) ^ j

/-- Adding one dyadic block costs at most its own value up to sublinear
error. The number of preceding blocks is fixed before taking the limit. -/
def H2 : Prop :=
  let score (A : Finset ℕ) : ℝ :=
    -Real.log |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|
  let F (N : ℕ) := Real.log (∑ A ∈ (Icc 1 N).powerset,
    Real.exp ((N : ℝ) * score A)) / N
  ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
    F ((m + 1) * 2 ^ j) ≤ F (m * 2 ^ j) + F (2 ^ j) + δ * (2 : ℝ) ^ j

lemma block_bound (F : ℕ → ℝ) (D B : ℕ) (r : ℝ)
    (step : ∀ m < B, F ((m + 1) * D) ≤ F (m * D) + r * D)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B) :
    F (b * D) ≤ F (a * D) + r * ((b : ℝ) * D - (a : ℝ) * D) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have hs := step b hb
    have hi := ih (by omega)
    push_cast
    linarith

lemma interpolate (F : ℕ → ℝ) (hzero : F 0 = 0) (c : ℝ)
    (dy : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
      |F (2 ^ j) - c * (2 : ℝ) ^ j| ≤ δ * (2 : ℝ) ^ j)
    (inc : ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
      F ((m + 1) * 2 ^ j) ≤ F (m * 2 ^ j) + F (2 ^ j) + δ * (2 : ℝ) ^ j)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ l u : ℕ, 0 < l ∧ l ≤ n ∧ n ≤ u ∧
      (c - ε) * n ≤ F l ∧ F u ≤ (c + ε) * n := by
  let δ := ε / 8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk'⟩ := exists_nat_gt (|c| / δ)
  have hk : |c| / δ < (2:ℝ)^k :=
    hk'.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)))
  let B : ℕ := 2 ^ (k + 1)
  have hs : ∀ᶠ j : ℕ in atTop, ∀ m ∈ range B,
      F ((m+1) * 2^j) ≤ F (m * 2^j) + F (2^j) + δ * (2:ℝ)^j :=
    (eventually_all_finset (range B)).mpr fun m _ => inc m δ hd
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((dy δ hd).and hs)
  filter_upwards [eventually_ge_atTop (2^(k+J))] with n hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog : k+J ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  let j := Nat.log 2 n - k
  let D : ℕ := 2 ^ j
  have hj : J ≤ j := by dsimp [j]; omega
  have hkj : k+j = Nat.log 2 n := by dsimp [j]; omega
  have hD : 0 < D := by dsimp [D]; positivity
  have hlo : 2^k * D ≤ n := by
    unfold D
    rw [← pow_add,hkj]
    exact Nat.pow_log_le_self _ hn0.ne'
  have htop : B * D = 2^(Nat.log 2 n + 1) := by
    dsimp [B,D]
    rw [← pow_add,show k+1+j=Nat.log 2 n+1 by omega]
  have hhi : n < B * D := by rw [htop]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have htwice : B * D ≤ 2*n := by
    rw [htop,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn0.ne')
  let m := n / D
  have hmlo : 2^k ≤ m := (Nat.le_div_iff_mul_le hD).mpr hlo
  have hmn : m * D ≤ n := Nat.div_mul_le_self _ _
  have hnu : n < (m+1) * D := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hD
  have hmb : m < B := by
    by_contra! h
    exact (not_le_of_gt hhi) ((Nat.mul_le_mul_right _ h).trans hmn)
  have step (i : ℕ) (hi : i < B) :
      F ((i+1)*D) ≤ F (i*D) + (c+2*δ)*D := by
    have h := (hJ j hj).2 i (mem_range.mpr hi)
    have h' := (abs_le.mp (hJ j hj).1).2
    dsimp [D]
    push_cast
    linarith
  have front := block_bound F D B _ step 0 (m+1) (Nat.zero_le _) hmb
  have back := block_bound F D B _ step m B hmb.le le_rfl
  simp only [zero_mul,hzero,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at front
  have endpoint : (c-δ)*((B:ℝ)*D) ≤ F (B*D) := by
    rw [← Nat.cast_mul,htop,Nat.cast_pow,Nat.cast_ofNat]
    have h := (abs_le.mp (hJ (Nat.log 2 n+1) (by omega)).1).1
    linarith
  have mesh : |c| * D ≤ δ*n := by
    calc
      _ ≤ ((2:ℝ)^k * δ) * D := by
        gcongr
        exact ((div_lt_iff₀ hd).mp hk).le
      _ = δ * ((2:ℝ)^k * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) hd.le
  have ht : (B:ℝ)*D ≤ 2*n := by exact_mod_cast htwice
  have hl : (m:ℝ)*D ≤ n := by exact_mod_cast hmn
  have hu : (n:ℝ) ≤ ((m:ℝ)+1)*D := by exact_mod_cast hnu.le
  have hu' : ((m:ℝ)+1)*D ≤ 2*n :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_right D (show m+1 ≤ B from hmb)) ht
  have err (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ D) : c*x ≤ δ*n :=
    le_trans (mul_le_mul (le_abs_self _) hx' hx (abs_nonneg _)) mesh
  have heq : ε = 8*δ := by unfold δ; ring
  have hpos : 0 < m := lt_of_lt_of_le (by positivity) hmlo
  refine ⟨m*D,(m+1)*D,Nat.mul_pos hpos hD,hmn,hnu.le,?_,?_⟩
  · have h := err (n-(m:ℝ)*D) (by linarith) (by linarith)
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left ht hd.le, show 0 ≤ δ*((m:ℝ)*D) by positivity,
      show 0 ≤ δ*(n:ℝ) by positivity]
  · have h := err (((m:ℝ)+1)*D-n) (by linarith) (by linarith)
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left hu' hd.le, show 0 ≤ δ*(n:ℝ) by positivity]

/-- The loss from summing over all subsets is bounded independently of N. -/
lemma soft_bounds (score : Finset ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    let v := Real.log (∑ A ∈ (Icc 1 N).powerset,
      Real.exp ((N : ℝ) * score A)) / N
    (∀ A ⊆ Icc 1 N, score A ≤ v) ∧
      ∃ A ⊆ Icc 1 N, v ≤ score A + Real.log 2 := by
  let S := (Icc 1 N).powerset
  let w (A : Finset ℕ) := Real.exp ((N : ℝ) * score A)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : S.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hp : 0 < ∑ A ∈ S, w A :=
    sum_pos (fun _ _ => Real.exp_pos _) hS
  constructor
  · intro A hA
    have hs : w A ≤ ∑ B ∈ S, w B :=
      single_le_sum (f := w) (fun _ _ => (Real.exp_pos _).le)
        (show A ∈ S from mem_powerset.mpr hA)
    rw [le_div_iff₀ hn,Real.le_log_iff_exp_le hp,mul_comm]
    exact hs
  · obtain ⟨A,hA,hmax⟩ := exists_max_image S score hS
    refine ⟨A,mem_powerset.mp hA,?_⟩
    have hc : S.card = 2^N := by simp [S,card_powerset,Nat.card_Icc]
    have hs : (∑ B ∈ S, w B) ≤ ∑ _B ∈ S, w A :=
      sum_le_sum fun B hB => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hmax B hB) hn.le)
    rw [div_le_iff₀ hn,Real.log_le_iff_le_exp hp]
    refine hs.trans ?_
    rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow,Nat.cast_ofNat,
      add_mul,Real.exp_add,mul_comm (Real.log 2),Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm (score A),mul_comm]

lemma positive_gap (q : ℚ) (hq : q ≠ 1) : 0 < |1 - (q : ℝ)| :=
  abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hq)))

theorem main : H1 → H2 → OMA.R_Erdos311_erdos_311_R1.H2 := by
  let score (A : Finset ℕ) : ℝ :=
    -Real.log |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|
  let F (N : ℕ) := Real.log (∑ A ∈ (Icc 1 N).powerset,
    Real.exp ((N : ℝ) * score A)) / N
  rintro ⟨c,hc,dy⟩ inc
  refine ⟨c,hc,?_⟩
  intro ε he
  let δ := min (ε / 2) (c / 4)
  have hc0 := hc.1
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdε : 2*δ ≤ ε := by linarith [show δ ≤ ε / 2 from min_le_left _ _]
  have hdc : 2*δ < c := by linarith [show δ ≤ c / 4 from min_le_right _ _]
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.log 2 / δ)
  have grid := interpolate F (by simp [F]) c dy inc δ hd
  filter_upwards [grid,eventually_ge_atTop K] with n h hn
  obtain ⟨l,u,hl,hln,hnu,hlow,hupp⟩ := h
  have hn0 : 0 < n := hl.trans_le hln
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have cost : Real.log 2 < δ*n := by
    rw [mul_comm,← div_lt_iff₀ hd]
    exact hK.trans_le (by exact_mod_cast hn)
  constructor
  · intro A hA hne
    have hsub : A ⊆ Icc 1 u := hA.trans (Icc_subset_Icc le_rfl hnu)
    have hscore : score A ≤ F u := (soft_bounds score u (hn0.trans_le hnu)).1 A hsub
    rw [← Real.le_log_iff_exp_le (positive_gap _ hne)]
    dsimp [score] at hscore
    linarith [mul_le_mul_of_nonneg_right (show δ ≤ ε by linarith) hn'.le]
  · obtain ⟨A,hA,ha⟩ := (soft_bounds score l hl).2
    change F l ≤ score A + Real.log 2 at ha
    have hpos : 0 < score A := by
      linarith [mul_pos (sub_pos.mpr hdc) hn']
    have hne : (∑ n ∈ A, (1:ℚ) / n) ≠ 1 := by
      intro hunit
      unfold score at hpos
      rw [hunit] at hpos
      simp at hpos
    refine ⟨A,hA.trans (Icc_subset_Icc le_rfl hln),hne,?_⟩
    rw [← Real.log_le_iff_le_exp (positive_gap _ hne)]
    dsimp [score] at ha
    linarith [mul_le_mul_of_nonneg_right hdε hn'.le]

/-- The two estimates lose no strength. The original bounds force both,
including the one-sided inequality at every fixed block index. -/
theorem converse : OMA.R_Erdos311_erdos_311_R1.H2 → H1 ∧ H2 := by
  let score (A : Finset ℕ) : ℝ :=
    -Real.log |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|
  let F (N : ℕ) := Real.log (∑ A ∈ (Icc 1 N).powerset,
    Real.exp ((N : ℝ) * score A)) / N
  rintro ⟨c,hc,bounds⟩
  have hc0 := hc.1
  have rate (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n : ℕ in atTop, |F n - c*n| ≤ η*n := by
    obtain ⟨K,hK⟩ := exists_nat_gt (Real.log 2 / (η/2))
    filter_upwards [bounds (η/2) (half_pos hη),eventually_ge_atTop K,
      eventually_ge_atTop 1] with n hb hn hn1
    have cost : Real.log 2 < η/2*n := by
      rw [mul_comm,← div_lt_iff₀ (half_pos hη)]
      exact hK.trans_le (by exact_mod_cast hn)
    have hn0 : 0 < n := hn1
    obtain ⟨lo,A,hA,hne,hi⟩ := hb
    have hs : score A ≤ F n := (soft_bounds score n hn0).1 A hA
    rw [← Real.log_le_iff_le_exp (positive_gap _ hne)] at hi
    obtain ⟨B,hB,hmax⟩ := (soft_bounds score n hn0).2
    change F n ≤ score B + Real.log 2 at hmax
    have hscore : score B ≤ (c + η/2)*n := by
      unfold score
      by_cases h : (∑ i ∈ B, (1:ℚ) / i) = 1
      · rw [h,Rat.cast_one,sub_self,abs_zero,Real.log_zero,neg_zero]
        positivity
      · have hlow := lo B hB h
        rw [← Real.le_log_iff_exp_le (positive_gap _ h)] at hlow
        linarith
    unfold score at hs
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ η*(n:ℝ) by positivity]
  constructor
  · refine ⟨c,hc,?_⟩
    intro δ hd
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (rate δ hd)
    filter_upwards [eventually_ge_atTop J] with j hj
    have h := hJ (2^j) (hj.trans (Nat.lt_two_pow_self.le))
    push_cast at h
    exact h
  · intro m δ hd
    let η := δ / (2*((m:ℝ)+1))
    have he : 0 < η := by unfold η; positivity
    have hid : η * (2*((m:ℝ)+1)) = δ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (rate η he)
    filter_upwards [eventually_ge_atTop J] with j hj
    have hbig : J ≤ 2^j := hj.trans Nat.lt_two_pow_self.le
    have hbound (a : ℕ) : |F (a*2^j) - c*((a:ℝ)*2^j)| ≤ η*((a:ℝ)*2^j) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [F]
      have h := hJ (a*2^j) (hbig.trans (Nat.le_mul_of_pos_left _ ha))
      push_cast at h
      exact h
    have hu := (abs_le.mp (hbound (m+1))).2
    have hl := (abs_le.mp (hbound m)).1
    have h1 := (abs_le.mp (hJ (2^j) hbig)).1
    push_cast at hu h1
    change F ((m+1)*2^j) ≤ F (m*2^j) + F (2^j) + δ*(2:ℝ)^j
    linarith [congrArg (fun x : ℝ => x * (2:ℝ)^j) hid]

end OMA.R_Erdos311_erdos_311_R1_H2_R2

