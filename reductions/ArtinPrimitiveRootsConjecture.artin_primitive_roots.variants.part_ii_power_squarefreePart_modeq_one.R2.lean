import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

/-!
# Reduce Artin's primitive root conjecture (odd power, `b₀ ≡ 1 mod 4`) via Hooley's GRH framework and base bounds

Proves unconditionally from the perfect-power-free condition on `b` and oddness of `m > 1` that
`2 ≤ b`, `3 ≤ m`, and `8 ≤ a = b^m`. Decomposes the density formula into Hooley's 1967 conditional
theorem (`H1`, deducing the entangled Artin density from `HooleyHypothesis a`) and the generalized
Riemann hypothesis `HooleyHypothesis a` for Dedekind zeta functions of Kummer extensions
`ℚ(ζ_k, a^{1/k})` (`H2`).
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R2

open ArtinPrimitiveRootsConjecture

private theorem two_le_of_not_perfect_power {b : ℕ} (hb : ∀ u v, 1 < u → b ≠ v ^ u) : 2 ≤ b := by
  by_contra hlt
  interval_cases b
  · exact hb 2 0 (by omega) (by norm_num)
  · exact hb 2 1 (by omega) (by norm_num)

private theorem three_le_of_odd_gt_one {m : ℕ} (hm₁ : 1 < m) (hm₂ : Odd m) : 3 ≤ m := by
  rcases hm₂ with ⟨k, rfl⟩
  omega

private theorem eight_le_pow {b m : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m) : 8 ≤ b ^ m := by
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
    _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm

/-- Hooley's 1967 conditional density theorem for odd powers `a = b^m` (`2 ≤ b`, `3 ≤ m`,
`b.squarefreePart ≡ 1 [MOD 4]`) under `HooleyHypothesis a`. -/
def H1 : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → 2 ≤ b → 8 ≤ a → (∀ u v, 1 < u → b ≠ v ^ u) → 3 ≤ m →
    Odd m → b.squarefreePart ≡ 1 [MOD 4] → HooleyHypothesis a →
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime}

/-- Dedekind GRH (`HooleyHypothesis a`) for odd powers `a = b^m` (`2 ≤ b`, `3 ≤ m`,
`b.squarefreePart ≡ 1 [MOD 4]`). -/
def H2 : Prop :=
  ∀ (a m b : ℕ), a = b ^ m → 2 ≤ b → 8 ≤ a → (∀ u v, 1 < u → b ≠ v ^ u) → 3 ≤ m →
    Odd m → b.squarefreePart ≡ 1 [MOD 4] → HooleyHypothesis a

theorem main : H1 → H2 →
    type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one := by
  intro h1 h2 a m b ha hb hm₁ hm₂ hb'
  have hb2 : 2 ≤ b := two_le_of_not_perfect_power hb
  have hm3 : 3 ≤ m := three_le_of_odd_gt_one hm₁ hm₂
  have ha8 : 8 ≤ a := ha ▸ eight_le_pow hb2 hm3
  exact h1 a m b ha hb2 ha8 hb hm3 hm₂ hb' (h2 a m b ha hb2 ha8 hb hm3 hm₂ hb')

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R2
