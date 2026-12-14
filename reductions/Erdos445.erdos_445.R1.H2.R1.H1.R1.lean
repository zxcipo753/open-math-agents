import OMAReductions.R_Erdos445_erdos_445_R1_H2_R1

/-!
# Prime Residue Mod 4 Split (`p ≡ 1` vs. `p ≡ 3 (mod 4)`) for `Erdos445.erdos_445.R1.H2.R1.H1`

Combines thresholds via `max (max P₁ P₂) 3` so every prime `p ≥ 3` is odd and splits the
`k = 2` (`p ^ (3 / 4)` window) leaf `OMA.R_Erdos445_erdos_445_R1_H2_R1.H1` cleanly by residue
modulo `4`:
- `H1`: primes `p ≡ 1 (mod 4)`;
- `H2`: primes `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_Erdos445_erdos_445_R1_H2_R1_H1_R1

/-- `k = 2` (`p ^ (3 / 4)` window) inverse-pair bound for primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → p % 4 = 1 → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * 2) < p ^ (2 + 1) ∧
      r < b ∧ (b - r) ^ (2 * 2) < p ^ (2 + 1) ∧ a * b ≡ 1 [MOD p]

/-- `k = 2` (`p ^ (3 / 4)` window) inverse-pair bound for primes `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → p % 4 = 3 → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * 2) < p ^ (2 + 1) ∧
      r < b ∧ (b - r) ^ (2 * 2) < p ^ (2 + 1) ∧ a * b ≡ 1 [MOD p]

theorem main : H1 → H2 → OMA.R_Erdos445_erdos_445_R1_H2_R1.H1 := by
  rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
  refine ⟨max (max P₁ P₂) 3, fun p hp hprime r hr => ?_⟩
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  have hodd : p % 2 = 1 := by
    rcases hprime.eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h14 | h34
  · exact hP₁ p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp) hprime h14 r hr
  · exact hP₂ p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp) hprime h34 r hr

end OMA.R_Erdos445_erdos_445_R1_H2_R1_H1_R1
