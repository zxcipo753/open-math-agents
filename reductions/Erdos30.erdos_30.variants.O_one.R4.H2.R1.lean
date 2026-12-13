import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R4

/-!
# Split of `Erdos30.erdos_30.variants.O_one.R4.H2` by Parity of Stride Parameter `s`

Separates the stride-6 square Sidon upper-capacity core (`150 ≤ s`) into even `s` (`H1`) and
odd `s` (`H2`), recombining additive constants via `k = max k₁ k₂`.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1

/-- Stride-6 square Sidon upper-capacity core for even `s ≥ 150`. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ s m : ℕ, 150 ≤ s → Even s → 6 * s < m →
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
      2 * (A.filter (· ≤ (6 * s) ^ 2 / 2)).card < 9 * s ∧
      2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s) →
    m ≤ 6 * s + k

/-- Stride-6 square Sidon upper-capacity core for odd `s ≥ 151`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ s m : ℕ, 151 ≤ s → Odd s → 6 * s < m →
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((6 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
      2 * (A.filter (· ≤ (6 * s) ^ 2 / 2)).card < 9 * s ∧
      2 * (A.filter ((6 * s) ^ 2 / 2 < ·)).card < 9 * s) →
    m ≤ 6 * s + k

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R4.H2 := by
  rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
  refine ⟨max k₁ k₂, fun s m hs hm hA => ?_⟩
  rcases Nat.even_or_odd s with hev | hodd
  · have hle := hk₁ s m hs hev hm hA
    have := le_max_left k₁ k₂
    omega
  · have hs151 : 151 ≤ s := by obtain ⟨t, ht⟩ := hodd; omega
    have hle := hk₂ s m hs151 hodd hm hA
    have := le_max_right k₁ k₂
    omega

end OMA.R_Erdos30_erdos_30_variants_O_one_R4_H2_R1
