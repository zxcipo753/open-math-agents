import OMAReductions.R_Green17_green_17_parts_ii_R1

/-!
# Vacuous Discharge of `1 < α`, Unit-Fraction Density Reduction (`α = 1 / m`), and Dimension-Parity Split for `Green17.green_17.parts.ii.R1.H2`

Unconditionally proves:
1. For `1 < α`, `α * 3 ^ n ≤ A.card` is vacuous (since `A.card ≤ 3 ^ n` by `card_le A` and
   `0 < 3 ^ n`), so any `c = 1` works vacuously for all `n`.
2. For `0 < α ≤ 1`, picking `m ≥ 1` with `1 / m ≤ α` reduces density `α` to unit-fraction density
   `1 / m` by monotonicity, and `min c₁ c₂` combines positive constants across complementary
   dimensions.

Splits `Green17.green_17.parts.ii.R1.H2` cleanly by parity of the ambient dimension `n` into:
- `H1`: even dimensions `Even n` at unit-fraction densities `1 / m`;
- `H2`: odd dimensions `Odd n` at unit-fraction densities `1 / m`.
-/

namespace OMA.R_Green17_green_17_parts_ii_R1_H2_R1

open Filter Green17

/-- Even-dimensional non-symmetric restricted 3-AP lower bound at unit-fraction densities `1 / m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∀ A : Finset (𝔽₃ n), ¬ IsSymmetric A → (1 / (m : ℝ)) * 3 ^ n ≤ (A.card : ℝ) →
      c * 6 ^ n ≤ (numRestrictedAPs A : ℝ)

/-- Odd-dimensional non-symmetric restricted 3-AP lower bound at unit-fraction densities `1 / m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Odd n →
    ∀ A : Finset (𝔽₃ n), ¬ IsSymmetric A → (1 / (m : ℝ)) * 3 ^ n ≤ (A.card : ℝ) →
      c * 6 ^ n ≤ (numRestrictedAPs A : ℝ)

theorem main : H1 → H2 → OMA.R_Green17_green_17_parts_ii_R1.H2 := by
  intro hev hodd α hα
  by_cases hgt : 1 < α
  · refine ⟨1, by norm_num, Eventually.of_forall fun n A _ hA => ?_⟩
    exfalso
    have hcard : (A.card : ℝ) ≤ 3 ^ n := OMA.R_Green17_green_17_parts_ii_R1.card_le A
    have h3pos : (0 : ℝ) < 3 ^ n := by positivity
    nlinarith
  · obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hα
    have hle : 1 / ((m₀ + 1 : ℕ) : ℝ) ≤ α := by push_cast; exact le_of_lt hm₀
    obtain ⟨c₁, hc₁, h₁⟩ := hev (m₀ + 1) (by omega)
    obtain ⟨c₂, hc₂, h₂⟩ := hodd (m₀ + 1) (by omega)
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
    filter_upwards [h₁, h₂] with n hn1 hn2 A hnsym hA
    have h3nn : (0 : ℝ) ≤ 3 ^ n := by positivity
    have h6nn : (0 : ℝ) ≤ 6 ^ n := by positivity
    have hA' : (1 / ((m₀ + 1 : ℕ) : ℝ)) * 3 ^ n ≤ (A.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hle h3nn) hA
    rcases Nat.even_or_odd n with he | ho
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) h6nn) (hn1 he A hnsym hA')
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) h6nn) (hn2 ho A hnsym hA')

end OMA.R_Green17_green_17_parts_ii_R1_H2_R1
