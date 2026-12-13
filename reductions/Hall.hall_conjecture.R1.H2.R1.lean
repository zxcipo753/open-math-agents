import OMAReductions.R_Hall_hall_conjecture_R1

/-!
## Eliminating the nearest square in the close window

Write x = a² + b with |b| ≤ a. The two successive remainders
c = 2y - 2a³ - 3ab and r = 3b² - 4ac satisfy
  8(y² - x³) = b³ + 2c² - (2a² + 3b)r.
In a sufficiently close pair the second remainder is nonzero and has
the sign of b. Eliminating a gives a quadratic in c² with discriminant
proportional to (b² + r)³. The two bounds below concern its small
nonzero values on the progression 4c ∣ 3b² - r.
-/

namespace OMA.R_Hall_hall_conjecture_R1_H2_R1

private theorem nearest (x : ℕ) :
    ∃ a : ℤ, 0 ≤ a ∧ |(x : ℤ) - a ^ 2| ≤ a := by
  have lo : (x.sqrt : ℤ) ^ 2 ≤ x := by rw [sq]; exact_mod_cast Nat.sqrt_le x
  have hi : (x : ℤ) < ((x.sqrt : ℤ) + 1) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt x
  by_cases h : (x : ℤ) ≤ (x.sqrt : ℤ) ^ 2 + x.sqrt
  · exact ⟨x.sqrt, by positivity, abs_le.mpr (by constructor <;> omega)⟩
  · refine ⟨(x.sqrt : ℤ) + 1, by positivity, abs_le.mpr ?_⟩
    constructor <;> linarith

set_option maxHeartbeats 600000 in
private theorem first_bounds {a b c y D : ℤ}
    (ha : 32 ≤ a) (hb : |b| ≤ a) (hy : 0 ≤ y)
    (hc : c = 2 * y - 2 * a ^ 3 - 3 * a * b)
    (hd : 4 * D = c * (2 * y + 2 * a ^ 3 + 3 * a * b) - b ^ 2 * (3 * a ^ 2 + 4 * b))
    (hne : D ≠ 0) (hsmall : 8 * |D| < a) :
    4 ≤ |b| ∧ 0 < c ∧ c ≤ |b| := by
  have hdl := neg_le_abs D
  have hdu := le_abs_self D
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  have ha0 : 0 < a := by omega
  have ha2 : 32 * a ≤ a ^ 2 := by nlinarith
  have ha3 : 32 * a ^ 2 ≤ a ^ 3 := by linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  have hlo : -a < 4 * D := by omega
  have hhi : 4 * D < a := by omega
  have hfac : a < 2 * y + 2 * a ^ 3 + 3 * a * b := by
    linarith only [ha, ha2, ha3, hy, mul_le_mul_of_nonneg_left hl ha0.le]
  have hquad : a < 3 * a ^ 2 + 4 * b := by omega
  have hcpos : 0 < c := by
    by_contra! h
    have hn := mul_nonneg (sq_nonneg b) (show 0 ≤ 3 * a ^ 2 + 4 * b by omega)
    by_cases hz : c = 0
    · by_cases hb0 : b = 0
      · simp [hz, hb0] at hd
        omega
      have hb1 : 1 ≤ b ^ 2 := by
        rcases lt_or_gt_of_ne hb0 with h' | h' <;> nlinarith
      linarith only [hd, hz, hlo, hquad,
        mul_le_mul_of_nonneg_right hb1 (show 0 ≤ 3 * a ^ 2 + 4 * b by omega),
        congrArg (fun z => z * (2 * y + 2 * a ^ 3 + 3 * a * b)) hz]
    have hc1 : c ≤ -1 := by omega
    linarith only [hd, hlo, hfac, hn,
      mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 2 * y + 2 * a ^ 3 + 3 * a * b by omega)]
  have hf : a * (3 * a ^ 2 + 4 * b) + a <
      2 * y + 2 * a ^ 3 + 3 * a * b := by
    linarith only [ha, ha2, ha3, hy, hc, hcpos, mul_le_mul_of_nonneg_left hl ha0.le]
  have hbound : b ^ 2 ≤ |b| * a := by
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_left hb (abs_nonneg b)
  have hlt : b ^ 2 * (3 * a ^ 2 + 4 * b) ≤
      |b| * (a * (3 * a ^ 2 + 4 * b)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (by omega)
  have hstrong : a * (3 * a ^ 2 + 4 * b) < 2 * y + 2 * a ^ 3 + 3 * a * b := by
    linarith
  have hcle : c ≤ |b| := by
    by_contra! h
    have hlc : |b| + 1 ≤ c := by omega
    linarith only [hd, hhi, hfac, hlt,
      mul_le_mul_of_nonneg_right hlc (show 0 ≤ 2 * y + 2 * a ^ 3 + 3 * a * b by omega),
      mul_le_mul_of_nonneg_left hstrong.le (abs_nonneg b)]
  refine ⟨?_, hcpos, hcle⟩
  by_contra! h
  have hab := abs_nonneg b
  have hb9 : b ^ 2 ≤ 9 := by
    have : |b| ≤ 3 := by omega
    linarith only [sq_abs b, mul_self_le_mul_self (abs_nonneg b) this]
  have h1 := mul_le_mul_of_nonneg_right hb9 (show 0 ≤ 3 * a ^ 2 + 4 * b by omega)
  have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ c by omega)
    (show 0 ≤ 2 * y + 2 * a ^ 3 + 3 * a * b by omega)
  linarith only [ha, ha2, ha3, hu, hd, hhi, hf, h1, h2,
    mul_le_mul_of_nonneg_left hl ha0.le]

set_option maxHeartbeats 600000 in
private theorem second_bounds {a b c r D : ℤ}
    (ha : 32 ≤ a) (hb : |b| ≤ a) (h4 : 4 ≤ |b|) (hc : 0 < c) (hct : c ≤ |b|)
    (hd : 8 * D = b ^ 3 + 2 * c ^ 2 - (2 * a ^ 2 + 3 * b) * r)
    (hr : 3 * b ^ 2 - r = 4 * c * a) (hsmall : 8 * |D| < a) :
    0 < b * r ∧ |r| < |b| ∧ a ^ 2 < |b| ^ 3 := by
  have hdl := neg_le_abs D
  have hdu := le_abs_self D
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  have ha2 : 32 * a ≤ a ^ 2 := by nlinarith
  have hfac : 2 * a ^ 2 - 3 * a ≤ 2 * a ^ 2 + 3 * b := by omega
  have hf : 0 < 2 * a ^ 2 + 3 * b := by omega
  have hc2 : c ^ 2 ≤ |b| ^ 2 := pow_le_pow_left₀ hc.le hct 2
  have hcube : 4 * |b| ^ 2 ≤ |b| ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg |b|)]
  have hs : 0 < b * r := by
    by_contra! hn
    have hr0 : 0 ≤ r := by
      by_contra! hrn
      have hbn : 0 ≤ b := by
        by_contra! h
        exact (not_lt.mpr hn) (mul_pos_of_neg_of_neg h hrn)
      have hr1 : r ≤ -1 := by omega
      linarith only [hd, pow_nonneg hbn 3, sq_nonneg c, ha, ha2, hfac,
        mul_le_mul_of_nonneg_left hr1 hf.le, show 8 * D < a by omega]
    have ht : 4 * a ≤ 3 * b ^ 2 := by
      linarith only [hr, hr0, mul_le_mul_of_nonneg_right (show 1 ≤ c by omega)
        (show 0 ≤ a by omega)]
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h] at h4 hcube
      have hrz : r = 0 := by
        by_contra hne
        exact (not_lt.mpr hn) (mul_pos (by omega) (by omega))
      rw [hrz, mul_zero] at hd
      linarith only [ht, hd, hcube, sq_nonneg c, ha, show 8 * D < a by omega]
    · rw [abs_of_nonpos h] at hc2 hcube
      linarith only [ht, hd, hcube, hc2, ha, mul_nonneg hf.le hr0,
        show -a < 8 * D by omega]
  have hupp : (2 * a ^ 2 - 3 * a) * |r| < |b| ^ 3 + 2 * |b| ^ 2 + a := by
    have he : (2 * a ^ 2 + 3 * b) * r = b ^ 3 + 2 * c ^ 2 - 8 * D := by linarith
    calc
      _ ≤ (2 * a ^ 2 + 3 * b) * |r| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      _ = |b ^ 3 + 2 * c ^ 2 - 8 * D| := by
        rw [← he, abs_mul, abs_of_pos hf]
      _ ≤ |b ^ 3| + |2 * c ^ 2| + |8 * D| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ < _ := by
        rw [abs_pow, abs_of_nonneg (show 0 ≤ 2 * c ^ 2 by positivity), abs_mul,
          abs_of_pos (show (0 : ℤ) < 8 by decide)]
        linarith
  have hr1 : 1 ≤ |r| := by
    have := abs_pos.mpr (right_ne_zero_of_mul hs.ne')
    omega
  refine ⟨hs, ?_, ?_⟩
  · by_contra! hn
    have hsq : |b| ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith only [ha, ha2, hupp, hsq,
      mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * a ^ 2 - 3 * a by omega),
      mul_le_mul_of_nonneg_right hsq (abs_nonneg b),
      mul_le_mul_of_nonneg_right ha2 (abs_nonneg b),
      mul_le_mul_of_nonneg_left h4 (sq_nonneg a)]
  · linarith only [ha, ha2, hupp, hcube,
      mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 2 * a ^ 2 - 3 * a by omega)]

private theorem use_bounds {a b c r D : ℤ} {K L : ℕ}
    (hp : ∀ t c s : ℤ, 4 ≤ t → 0 < c → c ≤ t → 0 < s → s < t →
      4 * c ∣ 3 * t ^ 2 - s → (3 * t ^ 2 - s) ^ 2 < 16 * c ^ 2 * t ^ 3 →
      let F := (4 * c ^ 2 + t ^ 3 - 3 * t * s) ^ 2 - (t ^ 2 + s) ^ 3
      64 * c ^ 2 ∣ F → F ≠ 0 → t ^ 2 * c ≤ (K : ℤ) * |F|)
    (hm : ∀ t c s : ℤ, 4 ≤ t → 0 < c → c ≤ t → 0 < s → s < t →
      4 * c ∣ 3 * t ^ 2 + s → (3 * t ^ 2 + s) ^ 2 < 16 * c ^ 2 * t ^ 3 →
      let F := (t ^ 3 + 3 * t * s - 4 * c ^ 2) ^ 2 - (t ^ 2 - s) ^ 3
      64 * c ^ 2 ∣ F → F ≠ 0 → t ^ 2 * c ≤ (L : ℤ) * |F|)
    (h4 : 4 ≤ |b|) (hc : 0 < c) (hct : c ≤ |b|)
    (hs : 0 < b * r) (hlt : |r| < |b|) (hfar : a ^ 2 < |b| ^ 3)
    (hr : 3 * b ^ 2 - r = 4 * c * a)
    (hf : (4 * c ^ 2 + b ^ 3 - 3 * b * r) ^ 2 - (b ^ 2 + r) ^ 3 = 64 * c ^ 2 * D)
    (hne : D ≠ 0) :
    a ≤ 64 * ((K : ℤ) + L) * |D| := by
  have hdiv : 4 * c ∣ 3 * b ^ 2 - r := ⟨a, hr⟩
  have hthin : (3 * b ^ 2 - r) ^ 2 < 16 * c ^ 2 * |b| ^ 3 := by
    rw [hr]
    linarith only [mul_lt_mul_of_pos_left hfar (sq_pos_of_pos hc)]
  have hn : 64 * c ^ 2 * D ≠ 0 := mul_ne_zero (by positivity) hne
  have hgap : b ^ 2 * c ≤ ((K : ℤ) + L) * |64 * c ^ 2 * D| := by
    rcases (mul_pos_iff.mp hs) with ⟨hb, hpos⟩ | ⟨hb, hneg⟩
    · rw [abs_of_pos hb] at h4 hct hlt hthin
      rw [abs_of_pos hpos] at hlt
      have h := hp b c r h4 hc hct hpos hlt hdiv hthin
      dsimp only at h
      rw [hf] at h
      exact (h (dvd_mul_right _ _) hn).trans
        (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _))
    · rw [abs_of_neg hb] at h4 hct hlt hthin
      rw [abs_of_neg hneg] at hlt
      have he : 3 * (-b) ^ 2 + -r = 3 * b ^ 2 - r := by ring
      have h := hm (-b) c (-r) h4 hc hct (neg_pos.mpr hneg) hlt
        (by rw [he]; exact hdiv) (by rw [he]; exact hthin)
      have he' : ((-b) ^ 3 + 3 * (-b) * (-r) - 4 * c ^ 2) ^ 2 -
          ((-b) ^ 2 - -r) ^ 3 = 64 * c ^ 2 * D := by
        rw [← hf]
        ring
      dsimp only at h
      rw [he', neg_sq] at h
      exact (h (dvd_mul_right _ _) hn).trans
        (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _))
  have hca : c * a ≤ b ^ 2 := by
    have hsq : |b| ≤ b ^ 2 := by nlinarith only [sq_abs b, h4]
    linarith only [hr, hsq, hlt, neg_le_abs r]
  rw [abs_mul, abs_of_pos (show 0 < 64 * c ^ 2 by positivity)] at hgap
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  linarith only [hgap, mul_le_mul_of_nonneg_right hca hc.le]

/-- Above the nearest square, with positive second remainder. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ t c s : ℤ, 4 ≤ t → 0 < c → c ≤ t → 0 < s → s < t →
    4 * c ∣ 3 * t ^ 2 - s → (3 * t ^ 2 - s) ^ 2 < 16 * c ^ 2 * t ^ 3 →
    let F := (4 * c ^ 2 + t ^ 3 - 3 * t * s) ^ 2 - (t ^ 2 + s) ^ 3
    64 * c ^ 2 ∣ F → F ≠ 0 → t ^ 2 * c ≤ (K : ℤ) * |F|

/-- Below the nearest square, writing b = -t and r = -s. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ t c s : ℤ, 4 ≤ t → 0 < c → c ≤ t → 0 < s → s < t →
    4 * c ∣ 3 * t ^ 2 + s → (3 * t ^ 2 + s) ^ 2 < 16 * c ^ 2 * t ^ 3 →
    let F := (t ^ 3 + 3 * t * s - 4 * c ^ 2) ^ 2 - (t ^ 2 - s) ^ 3
    64 * c ^ 2 ∣ F → F ≠ 0 → t ^ 2 * c ≤ (K : ℤ) * |F|

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R1.H2 := by
  rintro ⟨K, hp⟩ ⟨L, hm⟩
  refine ⟨64 * (K + L) + 34, by omega, ?_⟩
  intro x y _ _ hne _
  obtain ⟨a, ha0, hb⟩ := nearest x
  let b := (x : ℤ) - a ^ 2
  let c := 2 * (y : ℤ) - 2 * a ^ 3 - 3 * a * b
  let r := 3 * b ^ 2 - 4 * c * a
  let D := (y : ℤ) ^ 2 - (x : ℤ) ^ 3
  change |b| ≤ a at hb
  have hn : D ≠ 0 := sub_ne_zero.mpr hne
  have h1 : 1 ≤ |D| := by have := abs_pos.mpr hn; omega
  have hbase : a ≤ (64 * ((K : ℤ) + L) + 32) * |D| := by
    have hk : 0 ≤ 64 * ((K : ℤ) + L) * |D| := by positivity
    by_cases ha : 32 ≤ a
    · by_cases hsmall : 8 * |D| < a
      · have hd : 4 * D = c * (2 * y + 2 * a ^ 3 + 3 * a * b) - b ^ 2 * (3 * a ^ 2 + 4 * b) := by
          dsimp only [c, b, D]
          ring
        have hr : 3 * b ^ 2 - r = 4 * c * a := by dsimp only [r]; ring
        have he : 8 * D = b ^ 3 + 2 * c ^ 2 - (2 * a ^ 2 + 3 * b) * r := by
          dsimp only [r, c, b, D]
          ring
        obtain ⟨h4, hc, hct⟩ := first_bounds ha hb (Int.natCast_nonneg y) rfl hd hn hsmall
        obtain ⟨hs, hlt, hfar⟩ := second_bounds ha hb h4 hc hct he hr hsmall
        have hf : (4 * c ^ 2 + b ^ 3 - 3 * b * r) ^ 2 - (b ^ 2 + r) ^ 3 =
            64 * c ^ 2 * D := by
          linear_combination -8 * c ^ 2 * he - r * (3 * b ^ 2 - r + 4 * c * a) * hr
        linarith only [use_bounds hp hm h4 hc hct hs hlt hfar hr hf hn, h1]
      · linarith only [hk, hsmall, h1]
    · linarith only [hk, ha, h1]
  have hx : (x : ℤ) ≤ a ^ 2 + a := by
    have := (abs_le.mp hb).2
    dsimp only [b] at this
    linarith
  have hlarge : a + 1 ≤ (64 * ((K : ℤ) + L) + 34) * |D| := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ a + 1 by omega) hlarge 2
  rw [mul_pow, sq_abs] at hsq
  change (x : ℤ) < (↑(64 * (K + L) + 34 : ℕ) : ℤ) ^ 2 * D ^ 2
  push_cast
  linarith only [hsq, hx, ha0]

end OMA.R_Hall_hall_conjecture_R1_H2_R1
