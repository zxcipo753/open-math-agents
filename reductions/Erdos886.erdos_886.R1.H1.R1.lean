import OMAReductions.R_Erdos886_erdos_886_R1

/-!
# Residue-Class Split (`n ≡ 1 mod 4` vs. `n ≡ 3 mod 4`) for `Erdos886.erdos_886.R1.H1`

Combines divisor-count bounds via `max K₁ K₂` to split Ruzsa's short-interval divisor conjecture
on odd integers `Erdos886.erdos_886.R1.H1` cleanly by residue modulo `4`:
- `H1`: `n ≡ 1 (mod 4)`;
- `H2`: `n ≡ 3 (mod 4)`.
-/

namespace OMA.R_Erdos886_erdos_886_R1_H1_R1

open Filter

/-- Short-interval divisor count bound on `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ K : ℕ, ∀ᶠ n in atTop, n % 4 = 1 → (Erdos886.Erdos886Divisors n ε 1).card ≤ K

/-- Short-interval divisor count bound on `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ K : ℕ, ∀ᶠ n in atTop, n % 4 = 3 → (Erdos886.Erdos886Divisors n ε 1).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos886_erdos_886_R1.H1 := by
  intro h1 h3 ε hε0 hε4
  obtain ⟨K₁, hK₁⟩ := h1 ε hε0 hε4
  obtain ⟨K₂, hK₂⟩ := h3 ε hε0 hε4
  refine ⟨max K₁ K₂, ?_⟩
  filter_upwards [hK₁, hK₂] with n hn1 hn3 hodd
  obtain ⟨k, rfl⟩ := hodd
  have hmod : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
  rcases hmod with hm1 | hm3
  · exact le_trans (hn1 hm1) (le_max_left K₁ K₂)
  · exact le_trans (hn3 hm3) (le_max_right K₁ K₂)

end OMA.R_Erdos886_erdos_886_R1_H1_R1
