import OMAReductions.R_Erdos10_erdos_10_R1_H2_R1

/-!
# Prime-Target Discharge (`S = ∅`) and Mod-4 Residue Split (`Even m` vs. `Odd m`) for `Erdos10.erdos_10.R1.H2.R1.H2`

Unconditionally proves:
1. Whenever `2 * m + 1` is prime and `1 ≤ m`, taking `p = 2 * m + 1` and `S = ∅` immediately
   discharges `2 * m + 1 = p + 2 * ∑ e ∈ S, 2 ^ e` with `S.card = 0 ≤ k`.
2. Monotonicity in `k` and `M` allows combining separate bounds via `max k₁ k₂` and `max (max M₁ M₂) 1`.

Splits the remaining composite odd numbers `2 * m + 1` (`¬ (2 * m + 1).Prime`, `1 ≤ m`) cleanly
by the parity of `m` (equivalently `2 * m + 1 mod 4`) into:
- `H1`: composite `2 * m + 1 ≡ 1 (mod 4)` (`Even m`);
- `H2`: composite `2 * m + 1 ≡ 3 (mod 4)` (`Odd m`).
-/

namespace OMA.R_Erdos10_erdos_10_R1_H2_R1_H2_R2

/-- Composite odd numbers `2 * m + 1 ≡ 1 (mod 4)` (`Even m`, `¬ (2 * m + 1).Prime`). -/
def H1 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m → Even m → ¬ (2 * m + 1).Prime →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      ∃ S : Finset ℕ, S ⊆ Finset.range (Nat.log 2 m + 1) ∧ S.card ≤ k ∧
        2 * m + 1 = p + 2 * ∑ e ∈ S, 2 ^ e

/-- Composite odd numbers `2 * m + 1 ≡ 3 (mod 4)` (`Odd m`, `¬ (2 * m + 1).Prime`). -/
def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m → Odd m → ¬ (2 * m + 1).Prime →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      ∃ S : Finset ℕ, S ⊆ Finset.range (Nat.log 2 m + 1) ∧ S.card ≤ k ∧
        2 * m + 1 = p + 2 * ∑ e ∈ S, 2 ^ e

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1_H2_R1.H2 := by
  rintro ⟨k₁, M₁, h₁⟩ ⟨k₂, M₂, h₂⟩
  refine ⟨max k₁ k₂, max (max M₁ M₂) 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  by_cases hpr : (2 * m + 1).Prime
  · refine ⟨2 * m + 1, hpr, by omega, ∅, Finset.empty_subset _, by simp, by simp⟩
  · rcases Nat.even_or_odd m with hev | hodd
    · have hmM1 : M₁ ≤ m := le_trans (le_trans (le_max_left M₁ M₂) (le_max_left _ 1)) hm
      obtain ⟨p, hp, hp3, S, hSsub, hScard, heq⟩ := h₁ m hmM1 hev hpr
      exact ⟨p, hp, hp3, S, hSsub, le_trans hScard (le_max_left k₁ k₂), heq⟩
    · have hmM2 : M₂ ≤ m := le_trans (le_trans (le_max_right M₁ M₂) (le_max_left _ 1)) hm
      obtain ⟨p, hp, hp3, S, hSsub, hScard, heq⟩ := h₂ m hmM2 hodd hpr
      exact ⟨p, hp, hp3, S, hSsub, le_trans hScard (le_max_right k₁ k₂), heq⟩

end OMA.R_Erdos10_erdos_10_R1_H2_R1_H2_R2
