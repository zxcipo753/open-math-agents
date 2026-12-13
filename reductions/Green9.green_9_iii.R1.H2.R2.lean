import OMAReductions.R_Green9_green_9_iii_R1

/-!
# Exponent/Constant Monotonicity and Dimension-Parity Split (`Even n` vs. `Odd n`) for `Green9.green_9_iii.R1.H2`

Unconditionally proves that for any `n : ℕ`, `r = (Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4`
satisfies `r ≤ 5 ^ n` (since every subset of `𝔽₅ n` has cardinality at most `5 ^ n`), and hence
`r ^ k₁ * 5 ^ n ≤ C₁ ^ k₁ * (5 ^ n) ^ k₁` is monotone in both `k` (for `1 ≤ C₁`) and `C`.

Splits `Green9.green_9_iii.R1.H2` cleanly by the parity of the ambient dimension `n` into:
- `H1`: even dimensions `Even n` (`n = 2 * m`);
- `H2`: odd dimensions `Odd n` (`n = 2 * m + 1`).
-/

namespace OMA.R_Green9_green_9_iii_R1_H2_R2

private lemma maxAPFreeCard_le_five_pow (n : ℕ) :
    (Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 ≤ 5 ^ n := by
  classical
  have h1 : (Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 ≤ (Finset.univ : Finset (𝔽₅ n)).card := by
    unfold Finset.maxAPFreeCard
    refine Finset.sup_le fun S hS => ?_
    exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  have h2 : (Finset.univ : Finset (𝔽₅ n)).card = 5 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  omega

private lemma mono_k_C {r n k₁ k₂ C₁ C₂ : ℕ}
    (hr : r ≤ 5 ^ n) (hC1 : 1 ≤ C₁) (hk : k₁ ≤ k₂) (hC : C₁ ≤ C₂)
    (h : r ^ k₁ * 5 ^ n ≤ C₁ ^ k₁ * (5 ^ n) ^ k₁) :
    r ^ k₂ * 5 ^ n ≤ C₂ ^ k₂ * (5 ^ n) ^ k₂ := by
  have h1 : r ^ k₂ = r ^ k₁ * r ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have h2 : (5 ^ n) ^ k₂ = (5 ^ n) ^ k₁ * (5 ^ n) ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have h3 : C₁ ^ k₁ ≤ C₂ ^ k₂ := by
    calc C₁ ^ k₁ ≤ C₁ ^ k₂ := Nat.pow_le_pow_right hC1 hk
      _ ≤ C₂ ^ k₂ := Nat.pow_le_pow_left hC k₂
  have hdiff : r ^ (k₂ - k₁) ≤ (5 ^ n) ^ (k₂ - k₁) := Nat.pow_le_pow_left hr _
  rw [h1, h2]
  calc r ^ k₁ * r ^ (k₂ - k₁) * 5 ^ n = (r ^ k₁ * 5 ^ n) * r ^ (k₂ - k₁) := by ring
    _ ≤ (C₁ ^ k₁ * (5 ^ n) ^ k₁) * (5 ^ n) ^ (k₂ - k₁) := Nat.mul_le_mul h hdiff
    _ = C₁ ^ k₁ * ((5 ^ n) ^ k₁ * (5 ^ n) ^ (k₂ - k₁)) := by ring
    _ ≤ C₂ ^ k₂ * ((5 ^ n) ^ k₁ * (5 ^ n) ^ (k₂ - k₁)) := Nat.mul_le_mul_right _ h3

/-- Even-dimensional 4-AP-free bound in `𝔽₅ⁿ`. -/
def H1 : Prop :=
  ∃ k C N₀ : ℕ, 0 < k ∧ 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → Even n →
    ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4) ^ k * 5 ^ n ≤ C ^ k * (5 ^ n) ^ k

/-- Odd-dimensional 4-AP-free bound in `𝔽₅ⁿ`. -/
def H2 : Prop :=
  ∃ k C N₀ : ℕ, 0 < k ∧ 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → Odd n →
    ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4) ^ k * 5 ^ n ≤ C ^ k * (5 ^ n) ^ k

theorem main : H1 → H2 → OMA.R_Green9_green_9_iii_R1.H2 := by
  rintro ⟨k₁, C₁, N₁, hk₁, hC₁, h₁⟩ ⟨k₂, C₂, N₂, hk₂, hC₂, h₂⟩
  refine ⟨max k₁ k₂, max C₁ C₂, max N₁ N₂, lt_of_lt_of_le hk₁ (le_max_left k₁ k₂), fun n hn => ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · exact mono_k_C (maxAPFreeCard_le_five_pow n) hC₁ (le_max_left k₁ k₂) (le_max_left C₁ C₂)
      (h₁ n (le_trans (le_max_left N₁ N₂) hn) hev)
  · exact mono_k_C (maxAPFreeCard_le_five_pow n) hC₂ (le_max_right k₁ k₂) (le_max_right C₁ C₂)
      (h₂ n (le_trans (le_max_right N₁ N₂) hn) hodd)

end OMA.R_Green9_green_9_iii_R1_H2_R2
