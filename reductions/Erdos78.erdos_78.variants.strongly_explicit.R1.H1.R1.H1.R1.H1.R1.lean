import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1

/-!
# Constant Monotonicity and Extension-Tower Parity Split (`Even j` vs. `Odd j`) for `Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R1.H1.R1.H1`

Using monotonicity of the clique-size upper bound `(S.card : ℝ) < c * 3 ^ j` in `c` (`max c₁ c₂`),
splits the finite-field Paley-type clique bound over `𝔽₁₃[x]/(x^{3^j} - 2)` cleanly by the parity
of the tower level `j`:
- `H1`: even tower levels `Even j`;
- `H2`: odd tower levels `Odd j`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1_H1_R1

open Filter Polynomial

/-- Finite-field clique upper bound at even tower levels `Even j`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, Even j → ∀ S : Finset ℕ,
    (∀ u ∈ S, u < 2 ^ 3 ^ j) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      IsSquare (AdjoinRoot.mk (X ^ 3 ^ j - C 2 : (ZMod 13)[X])
        ((∑ i ∈ Finset.range (3 ^ j), if u.testBit i then X ^ i else 0) -
         (∑ i ∈ Finset.range (3 ^ j), if v.testBit i then X ^ i else 0)))) →
    (S.card : ℝ) < c * 3 ^ j

/-- Finite-field clique upper bound at odd tower levels `Odd j`. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, Odd j → ∀ S : Finset ℕ,
    (∀ u ∈ S, u < 2 ^ 3 ^ j) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      IsSquare (AdjoinRoot.mk (X ^ 3 ^ j - C 2 : (ZMod 13)[X])
        ((∑ i ∈ Finset.range (3 ^ j), if u.testBit i then X ^ i else 0) -
         (∑ i ∈ Finset.range (3 ^ j), if v.testBit i then X ^ i else 0)))) →
    (S.card : ℝ) < c * 3 ^ j

theorem main :
    H1 → H2 → OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨c₁, hc₁, h₁⟩ ⟨c₂, _, h₂⟩
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), ?_⟩
  filter_upwards [h₁, h₂] with j hj1 hj2 S hS hclq
  have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ j := by positivity
  rcases Nat.even_or_odd j with hev | hodd
  · exact lt_of_lt_of_le (hj1 hev S hS hclq) (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) h3nn)
  · exact lt_of_lt_of_le (hj2 hodd S hS hclq) (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) h3nn)

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R1_H1_R1_H1_R1
