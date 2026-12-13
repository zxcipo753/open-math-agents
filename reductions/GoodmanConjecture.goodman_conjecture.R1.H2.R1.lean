import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1

/-!
# Scaling normalization, vanishing-coefficient closure, and exact bivalent (`p = 2`) reduction of Goodman's conjecture (`p ≥ 2`)

For every `p ≥ 2` and `n > p`, we prove unconditionally:
1. **Nonnegativity & vanishing-coefficient closure** (`goodmanBound_nonneg`): `goodmanBound f p n ≥ 0`,
   discharging all `p`-valent normalized functions with `coeff f n = 0` (including all polynomials of
   degree `≤ p`).
2. **Exact bivalent (`p = 2`) closed form** (`goodmanBound_two`):
   `goodmanBound f 2 n = (n * (n^2 - 4) / 3) * ‖coeff f 1‖ + (n * (n^2 - 1) / 6) * ‖coeff f 2‖`.
3. **Scaling invariance & unit-coefficient normalization** (`isPValent_const_mul`, `coeff_const_mul`,
   `goodmanBound_const_mul`): scaling `f ↦ c * f` (`c ≠ 0`) preserves `IsPValent f p` and
   `IsNormalized f`, scales `coeff` by `c`, and scales `goodmanBound` by `‖c‖`. Taking
   `c = (coeff f n)⁻¹` reduces the general inequality `‖coeff f n‖ ≤ goodmanBound f p n` to the
   normalized case `coeff f n = 1`.

This splits `OMA.R_GoodmanConjecture_goodman_conjecture_R1.H2` into:
- `H1`: the normalized bivalent (`p = 2`, `coeff f n = 1`) Goodman-Robertson inequality in explicit
  closed form;
- `H2`: the normalized higher-valency (`p ≥ 3`, `coeff f n = 1`) Goodman inequality.
-/

open GoodmanConjecture Complex Set

namespace OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1

/-- Normalized bivalent (`p = 2`) Goodman-Robertson inequality in explicit closed form. -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ, ∀ n : ℕ, 2 < n → IsPValent f 2 → IsNormalized f → coeff f n = 1 →
    1 ≤ ((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * ‖coeff f 1‖ +
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * ‖coeff f 2‖

/-- Normalized higher-valency (`p ≥ 3`) Goodman coefficient bound. -/
def H2 : Prop :=
  ∀ f : ℂ → ℂ, ∀ p n : ℕ, 3 ≤ p → p < n → IsPValent f p → IsNormalized f → coeff f n = 1 →
    1 ≤ goodmanBound f p n

lemma goodmanBound_nonneg (f : ℂ → ℂ) (p n : ℕ) (hn : p < n) :
    0 ≤ goodmanBound f p n := by
  unfold goodmanBound
  refine Finset.sum_nonneg ?_
  intro k hk
  have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
  have hkn : (k : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt hkp hn)
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  have hnum : (0 : ℝ) ≤ (2 * k * (n + p).factorial : ℝ) := by positivity
  have hden : (0 : ℝ) ≤
      ((p - k).factorial * (p + k).factorial * (n - p - 1).factorial * ((n : ℝ) ^ 2 - k ^ 2)) := by
    positivity
  exact mul_nonneg (div_nonneg hnum hden) (norm_nonneg _)

lemma goodmanBound_two (f : ℂ → ℂ) (n : ℕ) (hn : 2 < n) :
    goodmanBound f 2 n =
      ((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * ‖coeff f 1‖ +
      ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * ‖coeff f 2‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold goodmanBound
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h5 : m + 3 + 2 = m + 5 := by omega
  have hsub : m + 3 - 2 - 1 = m := by omega
  have h21 : 2 - 1 = 1 := rfl
  have h22 : 2 - 2 = 0 := rfl
  have hfact : ((m + 5).factorial : ℝ) =
      ((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) *
        (m.factorial : ℝ) := by
    have f5 : (m + 5).factorial = (m + 5) * (m + 4).factorial := rfl
    have f4 : (m + 4).factorial = (m + 4) * (m + 3).factorial := rfl
    have f3 : (m + 3).factorial = (m + 3) * (m + 2).factorial := rfl
    have f2 : (m + 2).factorial = (m + 2) * (m + 1).factorial := rfl
    have f1 : (m + 1).factorial = (m + 1) * m.factorial := rfl
    rw [f5, f4, f3, f2, f1]
    push_cast
    ring
  have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hm4 : ((m : ℝ) + 4) ≠ 0 := by positivity
  have hm5 : ((m : ℝ) + 5) ≠ 0 := by positivity
  congr 1
  · congr 1
    rw [h5, hsub, h21]
    simp only [Nat.cast_one, one_pow, mul_one, Nat.factorial_one]
    have h3f : ((2 + 1).factorial : ℝ) = 6 := by norm_num
    rw [h3f, hfact]
    have hsq1 : (((m + 3 : ℕ) : ℝ) ^ 2 - 1) = ((m : ℝ) + 2) * ((m : ℝ) + 4) := by
      push_cast; ring
    rw [hsq1]
    push_cast
    field_simp [hmf, hm2, hm4]
    ring
  · congr 1
    rw [h5, hsub, h22]
    simp only [Nat.cast_ofNat, Nat.factorial_zero, Nat.cast_one, one_mul]
    have h4f : ((2 + 2).factorial : ℝ) = 24 := by norm_num
    rw [h4f, hfact]
    have hsq2 : (((m + 3 : ℕ) : ℝ) ^ 2 - 2 ^ 2) = ((m : ℝ) + 1) * ((m : ℝ) + 5) := by
      push_cast; ring
    rw [hsq2]
    push_cast
    field_simp [hmf, hm1, hm5]
    ring

lemma isPValent_const_mul {f : ℂ → ℂ} {p : ℕ} (hf : IsPValent f p) {c : ℂ} (hc : c ≠ 0) :
    IsPValent (fun z => c * f z) p where
  one_le_p := hf.one_le_p
  analyticOn := analyticOn_const.mul hf.analyticOn
  atMost := fun w => by
    have hset : {z ∈ Metric.ball (0 : ℂ) 1 | c * f z = w} =
        {z ∈ Metric.ball (0 : ℂ) 1 | f z = c⁻¹ * w} := by
      ext z
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      constructor
      · intro h
        rw [← h, inv_mul_cancel_left₀ hc]
      · intro h
        rw [h, mul_inv_cancel_left₀ hc]
    rw [hset]
    exact hf.atMost (c⁻¹ * w)
  exactly := by
    obtain ⟨w₀, hw₀⟩ := hf.exactly
    refine ⟨c * w₀, ?_⟩
    have hset : {z ∈ Metric.ball (0 : ℂ) 1 | c * f z = c * w₀} =
        {z ∈ Metric.ball (0 : ℂ) 1 | f z = w₀} := by
      ext z
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      exact mul_right_inj' hc
    rw [hset]
    exact hw₀

lemma isNormalized_const_mul {f : ℂ → ℂ} (hf' : IsNormalized f) (c : ℂ) :
    IsNormalized (fun z => c * f z) where
  map_zero := by simp [hf'.map_zero]

lemma coeff_const_mul (f : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    coeff (fun z => c * f z) k = c * coeff f k := by
  unfold coeff
  change iteratedDeriv k (c • f) 0 / (k.factorial : ℂ) =
    c * (iteratedDeriv k f 0 / (k.factorial : ℂ))
  rw [iteratedDeriv_const_smul_field]
  simp [smul_eq_mul, mul_div_assoc]

lemma goodmanBound_const_mul (f : ℂ → ℂ) (c : ℂ) (p n : ℕ) :
    goodmanBound (fun z => c * f z) p n = ‖c‖ * goodmanBound f p n := by
  unfold goodmanBound
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [coeff_const_mul, norm_mul]
  ring

theorem main : H1 → H2 → OMA.R_GoodmanConjecture_goodman_conjecture_R1.H2 := by
  intro h1 h2 f p n hp hf hf' hn
  by_cases hcn : coeff f n = 0
  · rw [hcn, norm_zero]
    exact goodmanBound_nonneg f p n hn
  · let c : ℂ := (coeff f n)⁻¹
    have hc : c ≠ 0 := inv_ne_zero hcn
    let g : ℂ → ℂ := fun z => c * f z
    have hg : IsPValent g p := isPValent_const_mul hf hc
    have hg' : IsNormalized g := isNormalized_const_mul hf' c
    have hgn : coeff g n = 1 := by
      dsimp only [g, c]
      rw [coeff_const_mul, inv_mul_cancel₀ hcn]
    have hgb : 1 ≤ goodmanBound g p n := by
      by_cases hp2 : p = 2
      · subst hp2
        rw [goodmanBound_two g n hn]
        exact h1 g n hn hg hg' hgn
      · exact h2 g p n (by omega) hn hg hg' hgn
    have hgb_eq : goodmanBound g p n = ‖coeff f n‖⁻¹ * goodmanBound f p n := by
      dsimp only [g, c]
      rw [goodmanBound_const_mul, norm_inv]
    rw [hgb_eq] at hgb
    have hpos : (0 : ℝ) < ‖coeff f n‖ := norm_pos_iff.mpr hcn
    have hmul := mul_le_mul_of_nonneg_left hgb hpos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul

end OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1
