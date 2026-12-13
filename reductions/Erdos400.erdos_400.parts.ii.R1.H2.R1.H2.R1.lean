import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1

/-!
# Concentration of factorial excess via a truncated optimization problem

Keep the binary constraint and all primes with cube at most the target.
The omitted constraints only involve two quotient sums. The binary digit
bound makes a first moment estimate for the cost of enforcing these
constraints sufficient, even though the target is a second moment.
-/

namespace OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1

open Nat Finset Filter
open scoped Topology

/-- Feasible coordinates for the truncated problem. -/
private def small {k : ℕ} (n : ℕ) (a : Fin k → ℕ) : Prop :=
  (∀ i, a i ≤ n) ∧ ∀ p : ℕ, p.Prime → p = 2 ∨ p ^ 3 ≤ n →
    (∑ i, ((a i)!).factorization p) ≤ (n !).factorization p

/-- The two remaining quotient tests enter as one combined budget per prime. -/
private def outer {k : ℕ} (n : ℕ) (a : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → n < p ^ 3 →
    (∑ i, (a i / p + a i / p ^ 2)) ≤ n / p + n / p ^ 2

private noncomputable def relaxed (k n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ a : Fin k → ℕ, small n a ∧ t = (∑ i, a i) - n}

private lemma two_terms {m p : ℕ} (hp : p.Prime) (hm : m < p ^ 3) :
    (m !).factorization p = m / p + m / p ^ 2 := by
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : 3 ≠ 0) hm)]
  simp [show Ico 1 3 = ({1, 2} : Finset ℕ) by decide]

private lemma feasible_iff {k n : ℕ} (hn : 0 < n) (a : Fin k → ℕ) :
    (∏ i, (a i)!) ∣ n ! ↔ small n a ∧ outer n a := by
  have nz : (∏ i, (a i)!) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => factorial_ne_zero _
  have test : (∏ i, (a i)!) ∣ n ! ↔
      ∀ p : ℕ, p.Prime → (∑ i, ((a i)!).factorization p) ≤ (n !).factorization p := by
    rw [← factorization_prime_le_iff_dvd nz (factorial_ne_zero _)]
    simp_rw [factorization_prod_apply (fun i _ => factorial_ne_zero (a i))]
  constructor
  · intro hd
    have ha (i : Fin k) : a i ≤ n := by
      have hi := (dvd_prod_of_mem (fun j => (a j)!) (mem_univ i)).trans hd
      exact le_of_not_gt fun h => (Nat.le_of_dvd (factorial_pos n) hi).not_gt
        ((Nat.factorial_lt hn).mpr h)
    refine ⟨⟨ha, fun p hp _ => test.mp hd p hp⟩, ?_⟩
    intro p hp hbig
    have he (i : Fin k) := two_terms hp ((ha i).trans_lt hbig)
    simpa only [he, two_terms hp hbig] using test.mp hd p hp
  · rintro ⟨⟨ha, hs⟩, ho⟩
    apply test.mpr
    intro p hp
    rcases le_or_gt (p ^ 3) n with h | h
    · exact hs p hp (.inr h)
    have he (i : Fin k) := two_terms hp ((ha i).trans_lt h)
    simpa only [he, two_terms hp h] using ho p hp h

private lemma binary (m : ℕ) :
    m = (m !).factorization 2 + (Nat.digits 2 m).sum := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have h : 1 * padicValNat 2 (m !) = m - (Nat.digits 2 m).sum :=
    sub_one_mul_padicValNat_factorial (p := 2) m
  have := Nat.digit_sum_le 2 m
  omega

private lemma cap (k n : ℕ) : relaxed k n ≤ k * (Nat.log 2 n + 1) := by
  apply csSup_le'
  rintro _ ⟨a, ha, rfl⟩
  have bound (i : Fin k) : a i ≤ ((a i)!).factorization 2 + (Nat.log 2 n + 1) := by
    conv_lhs => rw [binary (a i)]
    apply Nat.add_le_add_left
    by_cases h : a i = 0
    · simp [h]
    have hlen := (Nat.digits 2 (a i)).sum_le_card_nsmul 1 (fun d hd => by
      have := Nat.digits_lt_base (by decide : 1 < 2) hd
      omega)
    rw [Nat.length_digits 2 _ (by decide) h, smul_eq_mul, mul_one] at hlen
    exact hlen.trans (Nat.add_le_add_right (Nat.log_mono_right (ha.1 i)) _)
  have total := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at total
  have hv := ha.2 2 Nat.prime_two (.inl rfl)
  have := binary n
  omega

private lemma sandwich {k n d : ℕ} (hn : 2 ≤ n)
    (h : ∃ a : Fin k → ℕ, small n a ∧ outer n a ∧ relaxed k n ≤ (∑ i, a i) - n + d) :
    Erdos400.g k n ≤ relaxed k n ∧ relaxed k n ≤ Erdos400.g k n + d := by
  have pos : 0 < n := by omega
  have rb : BddAbove {t : ℕ | ∃ a : Fin k → ℕ, small n a ∧ t = (∑ i, a i) - n} := by
    refine ⟨k * n, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (Nat.sub_le _ _).trans (by simpa using sum_le_sum (s := univ) fun i _ => ha.1 i)
  constructor
  · apply csSup_le'
    rintro _ ⟨a, hd, rfl⟩
    exact le_csSup rb ⟨a, ((feasible_iff pos a).mp hd).1, rfl⟩
  · obtain ⟨a, ha, ho, he⟩ := h
    refine he.trans (Nat.add_le_add_right ?_ _)
    unfold Erdos400.g
    apply le_csSup _ (show (∑ i, a i) - n ∈
      {(∑ i, b i) - n | (b : Fin k → ℕ) (_ : (∏ i, (b i)!) ∣ n !)} from
        ⟨a, (feasible_iff pos a).mpr ⟨ha, ho⟩, rfl⟩)
    apply rb.mono
    rintro _ ⟨b, hd, rfl⟩
    exact ⟨b, ((feasible_iff pos b).mp hd).1, rfl⟩

private lemma log_cap (k n : ℕ) (hn : 2 ≤ n) :
    (relaxed k n : ℝ) / Real.log n ≤ 2 * k / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnr
  have hpow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
  apply (div_le_div_iff₀ (h2.trans_le hl) h2).mpr
  have hb : (relaxed k n : ℝ) ≤ (k : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by
    exact_mod_cast cap k n
  calc
    _ ≤ (k : ℝ) * ((Nat.log 2 n : ℝ) + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hb h2.le
    _ = (k : ℝ) * ((Nat.log 2 n : ℝ) * Real.log 2 + Real.log 2) := by ring
    _ ≤ (k : ℝ) * (Real.log n + Real.log n) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow hl) (by positivity)
    _ = _ := by ring

private lemma pointwise {k n d : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (h : 2 ≤ n → ∃ a : Fin k → ℕ, small n a ∧ outer n a ∧
      relaxed k n ≤ (∑ i, a i) - n + d) :
    ((Erdos400.g k n : ℝ) / Real.log n - c) ^ 2 ≤
      2 * ((relaxed k n : ℝ) / Real.log n - c) ^ 2 +
      (2 * (2 * k / Real.log 2)) * ((d : ℝ) / Real.log n) := by
  rcases eq_or_lt_of_le hn with he | hn'
  · subst n
    simp
    nlinarith [sq_nonneg c]
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  obtain ⟨hle, hcost⟩ := sandwich hn' (h hn')
  let u := (Erdos400.g k n : ℝ) / Real.log n
  let v := (relaxed k n : ℝ) / Real.log n
  have hu : 0 ≤ u := by unfold u; positivity
  have huv : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast hle) hl.le
  have hv : v ≤ 2 * k / Real.log 2 := log_cap k n hn'
  have hd : v - u ≤ (d : ℝ) / Real.log n := by
    apply sub_le_iff_le_add'.mpr
    unfold u v
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcost) hl.le
  have hs : (v - u) ^ 2 ≤ (2 * k / Real.log 2) * ((d : ℝ) / Real.log n) := by
    rw [sq]
    exact mul_le_mul ((sub_le_self v hu).trans hv) hd (sub_nonneg.mpr huv)
      ((hu.trans huv).trans hv)
  change (u - c) ^ 2 ≤ 2 * (v - c) ^ 2 + _
  nlinarith only [hs, sq_nonneg ((v - c) + (v - u))]

private lemma best_center (x : ℕ) (hx : 0 < x) (f : ℕ → ℝ) (c : ℝ) (h1 : f 1 = 0) :
    let m := (∑ n ∈ Icc 2 x, f n) / (x : ℝ)
    (∑ n ∈ Icc 2 x, (f n - m) ^ 2) ≤ ∑ n ∈ Icc 1 x, (f n - c) ^ 2 := by
  intro m
  have hi : Icc 1 x = insert 1 (Icc 2 x) := by
    ext n
    simp only [mem_insert, mem_Icc]
    omega
  have ho : (1 : ℕ) ∉ Icc 2 x := by simp
  have hm : (∑ n ∈ Icc 1 x, f n) = (x : ℝ) * m := by
    rw [hi, sum_insert ho, h1, zero_add]
    exact (mul_div_cancel₀ _ (by positivity : (x : ℝ) ≠ 0)).symm
  have hcard : ((Icc 1 x).card : ℝ) = x := by simp
  calc
    _ ≤ ∑ n ∈ Icc 1 x, (f n - m) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        hcard, ← Finset.sum_mul, ← Finset.mul_sum, hm]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (sq_nonneg (m - c))]

/-- Concentration for the truncated optimum around a moving center.
Index one has normalized value zero, accounting for the denominator x. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ c : ℕ → ℝ,
  Tendsto (fun x : ℕ =>
    (∑ n ∈ Icc 1 x, ((relaxed k n : ℝ) / Real.log n - c x) ^ 2) / (x : ℝ))
    atTop (𝓝 0)

/-- On average the omitted primes can be handled with sublogarithmic loss.
The coordinates may be redistributed when meeting the quotient tests. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ → ℕ,
  (∀ n : ℕ, 2 ≤ n → ∃ a : Fin k → ℕ, small n a ∧ outer n a ∧
    relaxed k n ≤ (∑ i, a i) - n + d n) ∧
  Tendsto (fun x : ℕ =>
    (∑ n ∈ Icc 1 x, (d n : ℝ) / Real.log n) / (x : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1.H2 := by
  intro hsmall houter k hk
  obtain ⟨c, hc⟩ := hsmall k hk
  obtain ⟨d, hd, hdlim⟩ := houter k hk
  let C : ℝ := 2 * (2 * k / Real.log 2)
  have upper := (hc.const_mul 2).add (hdlim.const_mul C)
  rw [mul_zero, mul_zero, add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards with x
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg x)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hb := best_center x hx (fun n => (Erdos400.g k n : ℝ) / Real.log n) (c x) (by simp)
    dsimp only at hb ⊢
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
    apply hb.trans
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun n hn => pointwise (mem_Icc.mp hn).1 (c x) (hd n)

end OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1
