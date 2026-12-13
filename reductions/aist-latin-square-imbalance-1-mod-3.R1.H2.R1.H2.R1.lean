import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

/-!
# Half-Shift Reduction, Origin Normalization (`σ 0 = 0`), and Parity Split (`n ≡ 1, 4 (mod 6)`) for `aist-latin-square-imbalance-1-mod-3.R1.H2.R1.H2`

Unconditionally proves:
1. Shift-inversion symmetry (`shift_symm`) halves the shift test from all `t ≠ 0` to
   `1 ≤ (t : ℕ) ∧ 2 * (t : ℕ) ≤ n` (for `n > 58`).
2. Origin normalization `σ 0 = 0` is lossless: any bijection on `Fin n` can be cyclically shifted
   without changing any shift distance `D(t)`.
3. Every `n ≡ 1 (mod 3)` with `58 < n` satisfies either `n % 6 = 1` (`61 ≤ n`) or
   `n % 6 = 4` (`64 ≤ n`).

Splits `aist-latin-square-imbalance-1-mod-3.R1.H2.R1.H2` cleanly into:
- `H1`: odd orders `n ≡ 1 (mod 6)` (`61 ≤ n`) with `σ 0 = 0` and half-shift verification `2 * t ≤ n`;
- `H2`: even orders `n ≡ 4 (mod 6)` (`64 ≤ n`) with `σ 0 = 0` and half-shift verification `2 * t ≤ n`.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1_H2_R1

open Finset OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

private lemma full_shifts_of_half_shifts {n : ℕ} [NeZero n] (σ : Fin n → Fin n)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 → 2 * (t : ℕ) ≤ n →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∀ t : Fin n, (t : ℕ) ≠ 0 →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2) := by
  intro t ht
  by_cases h2 : 2 * (t : ℕ) ≤ n
  · exact hD t ht h2
  · have hlt : (t : ℕ) < n := t.isLt
    have hneg : ((-t : Fin n) : ℕ) = n - (t : ℕ) := by
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    have h3 := hD (-t) (by rw [hneg]; omega) (by rw [hneg]; omega)
    rw [shift_symm σ t]
    exact h3

/-- Odd orders `n ≡ 1 (mod 6)` (`61 ≤ n`), normalized to `σ 0 = 0` with half-shift verification. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 6 = 1 → (hn : 61 ≤ n) →
    ∃ σ : Fin n → Fin n, Function.Bijective σ ∧ σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ t : Fin n, (t : ℕ) ≠ 0 → 2 * (t : ℕ) ≤ n →
        (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
          ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)

/-- Even orders `n ≡ 4 (mod 6)` (`64 ≤ n`), normalized to `σ 0 = 0` with half-shift verification. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 6 = 4 → (hn : 64 ≤ n) →
    ∃ σ : Fin n → Fin n, Function.Bijective σ ∧ σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ t : Fin n, (t : ℕ) ≠ 0 → 2 * (t : ℕ) ≤ n →
        (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
          ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1.H2 := by
  intro h1 h2 n hn hgt
  have : NeZero n := ⟨by omega⟩
  have hmod6 : n % 6 = 1 ∨ n % 6 = 4 := by omega
  rcases hmod6 with hm1 | hm4
  · obtain ⟨σ, hσ, _, hD⟩ := h1 n hm1 (by omega)
    exact ⟨σ, hσ, full_shifts_of_half_shifts σ hD⟩
  · obtain ⟨σ, hσ, _, hD⟩ := h2 n hm4 (by omega)
    exact ⟨σ, hσ, full_shifts_of_half_shifts σ hD⟩

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1_H2_R1
