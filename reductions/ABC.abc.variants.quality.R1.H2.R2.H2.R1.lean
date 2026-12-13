import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R2

/-!
# Mod-8 Parity Forcing (`Even x`, `y < z`, `3 ≤ z`) and Dyadic-Gap Reduction (`δ = 2⁻ᵐ`) for Two-Square ABC Quality (`R1.H2.R2.H2`)

Unconditionally establishes two arithmetic reductions for
`ABC.abc.variants.quality.R1.H2.R2.H2`:
1. Since `y` and `z` are both odd, `y ^ 2 ≡ 1 (mod 8)` and `z ^ 2 ≡ 1 (mod 8)`, so `4 * x + y ^ 2 = z ^ 2`
   forces `8 ∣ 4 * x`, i.e. `Even x`, and hence `2 ≤ x`, `y < z`, and `3 ≤ z`.
2. Since `1 ≤ ABC.radical (4 * x * y ^ 2 * z ^ 2)` for positive `x, y, z`, the inequality
   `rad ^ (1 + δ) < z ^ 2` is antitone in `δ > 0`, reducing `∀ δ > 0` to dyadic gaps
   `δ = (1 / 2 : ℝ) ^ m` (`m : ℕ`).

Splits the dyadic quality parameter into:
- `H1`: extreme quality (`m = 0`, `δ = 1`, i.e., `rad ^ 2 < z ^ 2`, equivalently `rad < z`);
- `H2`: general dyadic quality gaps (`1 ≤ m`, `δ = (1 / 2 : ℝ) ^ m`).
-/

namespace OMA.R_ABC_abc_variants_quality_R1_H2_R2_H2_R1

private lemma odd_sq_mod_eight {n : ℕ} (ho : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := ho
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [h]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have : 4 * ((m + m) * (m + m + 1)) + 1 = 8 * (m * (2 * m + 1)) + 1 := by ring
    omega
  · subst hm
    have : 4 * ((2 * m + 1) * (2 * m + 1 + 1)) + 1 = 8 * ((2 * m + 1) * (m + 1)) + 1 := by ring
    omega

private lemma parity_and_bounds {x y z : ℕ} (hx : 0 < x) (_hy : 0 < y)
    (hoy : Odd y) (hoz : Odd z) (heq : 4 * x + y ^ 2 = z ^ 2) :
    Even x ∧ y < z ∧ 3 ≤ z := by
  have hy8 : y ^ 2 % 8 = 1 := odd_sq_mod_eight hoy
  have hz8 : z ^ 2 % 8 = 1 := odd_sq_mod_eight hoz
  have hx_even : Even x := by
    rw [Nat.even_iff]
    omega
  have hx2 : 2 ≤ x := by
    rw [Nat.even_iff] at hx_even
    omega
  have hyz : y < z := by
    by_contra hle
    have : z ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hz3 : 3 ≤ z := by
    by_contra hlt
    have : z ^ 2 ≤ 4 := by
      have : z ≤ 2 := by omega
      nlinarith
    have hy1 : 1 ≤ y ^ 2 := by nlinarith
    omega
  exact ⟨hx_even, hyz, hz3⟩

/-- Extreme-quality two-square ABC triples (`rad < z`, i.e., `δ = 1`) with `Even x`, `y < z`, `3 ≤ z`. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ x y z : ℕ,
    0 < x → Even x → 0 < y → y < z → 3 ≤ z → Odd y → Odd z → Nat.Coprime x y →
    4 * x + y ^ 2 = z ^ 2 →
    ABC.radical (4 * x * y ^ 2 * z ^ 2) < z →
    ABC.radical (4 * x * y ^ 2 * z ^ 2) ≤ T

/-- Dyadic-gap two-square ABC triples (`1 ≤ m`, `δ = (1/2)^m`) with `Even x`, `y < z`, `3 ≤ z`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ x y z : ℕ,
    0 < x → Even x → 0 < y → y < z → 3 ≤ z → Odd y → Odd z → Nat.Coprime x y →
    4 * x + y ^ 2 = z ^ 2 →
    (ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ) ^ (1 + (1 / 2 : ℝ) ^ m) < (z : ℝ) ^ 2 →
    ABC.radical (4 * x * y ^ 2 * z ^ 2) ≤ T

theorem main :
    H1 → H2 → OMA.R_ABC_abc_variants_quality_R1_H2_R2.H2 := by
  intro h1 h2 δ hδ
  have hrad_ge1 : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      (1 : ℝ) ≤ (ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ) := by
    intro x y z hx hy hz
    have hpos : 0 < ABC.radical (4 * x * y ^ 2 * z ^ 2) :=
      Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast hpos
  by_cases hδ1 : 1 ≤ δ
  · obtain ⟨T, hT⟩ := h1
    refine ⟨T, fun x y z hx hy hz hoy hoz hcop heq hqual => ?_⟩
    obtain ⟨hev, hyz, hz3⟩ := parity_and_bounds hx hy hoy hoz heq
    have hr1 : (1 : ℝ) ≤ (ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ) := hrad_ge1 x y z hx hy hz
    have hsq : ((ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ)) ^ (2 : ℝ) < (z : ℝ) ^ 2 := by
      have hle : ((ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ)) ^ (2 : ℝ) ≤
          ((ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ)) ^ (1 + δ) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      exact lt_of_le_of_lt hle hqual
    have hlt_real : (ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ) < (z : ℝ) := by
      rw [Real.rpow_two] at hsq
      nlinarith [Nat.cast_nonneg (α := ℝ) (ABC.radical (4 * x * y ^ 2 * z ^ 2)),
        Nat.cast_nonneg (α := ℝ) z]
    have hlt_nat : ABC.radical (4 * x * y ^ 2 * z ^ 2) < z := by exact_mod_cast hlt_real
    exact hT x y z hx hev hy hyz hz3 hoy hoz hcop heq hlt_nat
  · obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
    let m : ℕ := max 1 r
    have hm1 : 1 ≤ m := le_max_left 1 r
    have hmr : r ≤ m := le_max_right 1 r
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ δ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmr).trans hr.le
    obtain ⟨T, hT⟩ := h2 m hm1
    refine ⟨T, fun x y z hx hy hz hoy hoz hcop heq hqual => ?_⟩
    obtain ⟨hev, hyz, hz3⟩ := parity_and_bounds hx hy hoy hoz heq
    have hr1 : (1 : ℝ) ≤ (ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ) := hrad_ge1 x y z hx hy hz
    have hle : (ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ) ^ (1 + (1 / 2 : ℝ) ^ m) ≤
        (ABC.radical (4 * x * y ^ 2 * z ^ 2) : ℝ) ^ (1 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    exact hT x y z hx hev hy hyz hz3 hoy hoz hcop heq (lt_of_le_of_lt hle hqual)

end OMA.R_ABC_abc_variants_quality_R1_H2_R2_H2_R1
