import FormalConjectures.GreensOpenProblems.«9»

/-!
# Dimension-Parity Split (`Even n` vs. `Odd n`) for Green's Open Problem 9(iii) (`R2`)

Splits `∃ c > 0, maxAPFreeCard 4 (𝔽₅^n) ≪ (5^n)^(1 - c)` into even dimensions (`H1`, exponent `c₁`)
and odd dimensions (`H2`, exponent `c₂`), recombining via `c = min c₁ c₂` using
`((5 : ℝ) ^ n) ^ (1 - cᵢ) ≤ ((5 : ℝ) ^ n) ^ (1 - min c₁ c₂)`.
-/

open Filter Asymptotics Green9

namespace OMA.R_Green9_green_9_iii_R2

/-- Even-dimension (`n = 2 * k`) power-saving bound for 4-AP-free subsets of `𝔽₅^n`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), (fun k : ℕ ↦ ((Finset.univ : Finset (𝔽₅ (2 * k))).maxAPFreeCard 4 : ℝ))
    =O[atTop] fun k : ℕ ↦ ((5 : ℝ) ^ (2 * k)) ^ (1 - c)

/-- Odd-dimension (`n = 2 * k + 1`) power-saving bound for 4-AP-free subsets of `𝔽₅^n`. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), (fun k : ℕ ↦ ((Finset.univ : Finset (𝔽₅ (2 * k + 1))).maxAPFreeCard 4 : ℝ))
    =O[atTop] fun k : ℕ ↦ ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - c)

theorem main : H1 → H2 → type_of% @Green9.green_9_iii := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  rw [Asymptotics.isBigO_iff] at h1 h2 ⊢
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  rw [Filter.eventually_atTop] at hC₁ hC₂
  obtain ⟨N₁, hN₁⟩ := hC₁
  obtain ⟨N₂, hN₂⟩ := hC₂
  refine ⟨max (max C₁ C₂) 0, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max N₁ N₂ + 1, fun n hn => ?_⟩
  have h5ge1 : (1 : ℝ) ≤ (5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hCnonneg : 0 ≤ max (max C₁ C₂) 0 := le_max_right _ _
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : n = 2 * k := by omega
    subst h2k
    have hpow : ((5 : ℝ) ^ (2 * k)) ^ (1 - c₁) ≤ ((5 : ℝ) ^ (2 * k)) ^ (1 - min c₁ c₂) :=
      Real.rpow_le_rpow_of_exponent_le h5ge1 (by linarith [min_le_left c₁ c₂])
    have hnn1 : 0 ≤ ((5 : ℝ) ^ (2 * k)) ^ (1 - c₁) := Real.rpow_nonneg (by positivity) _
    have hnn2 : 0 ≤ ((5 : ℝ) ^ (2 * k)) ^ (1 - min c₁ c₂) := Real.rpow_nonneg (by positivity) _
    have hstep := hN₁ k (by omega)
    rw [Real.norm_of_nonneg hnn1] at hstep
    rw [Real.norm_of_nonneg hnn2]
    calc ‖((Finset.univ : Finset (𝔽₅ (2 * k))).maxAPFreeCard 4 : ℝ)‖
        ≤ C₁ * ((5 : ℝ) ^ (2 * k)) ^ (1 - c₁) := hstep
      _ ≤ max (max C₁ C₂) 0 * ((5 : ℝ) ^ (2 * k)) ^ (1 - c₁) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hnn1
      _ ≤ max (max C₁ C₂) 0 * ((5 : ℝ) ^ (2 * k)) ^ (1 - min c₁ c₂) :=
          mul_le_mul_of_nonneg_left hpow hCnonneg
  · subst hk
    have hpow : ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - c₂) ≤ ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - min c₁ c₂) :=
      Real.rpow_le_rpow_of_exponent_le h5ge1 (by linarith [min_le_right c₁ c₂])
    have hnn1 : 0 ≤ ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - c₂) := Real.rpow_nonneg (by positivity) _
    have hnn2 : 0 ≤ ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - min c₁ c₂) := Real.rpow_nonneg (by positivity) _
    have hstep := hN₂ k (by omega)
    rw [Real.norm_of_nonneg hnn1] at hstep
    rw [Real.norm_of_nonneg hnn2]
    calc ‖((Finset.univ : Finset (𝔽₅ (2 * k + 1))).maxAPFreeCard 4 : ℝ)‖
        ≤ C₂ * ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - c₂) := hstep
      _ ≤ max (max C₁ C₂) 0 * ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - c₂) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hnn1
      _ ≤ max (max C₁ C₂) 0 * ((5 : ℝ) ^ (2 * k + 1)) ^ (1 - min c₁ c₂) :=
          mul_le_mul_of_nonneg_left hpow hCnonneg

end OMA.R_Green9_green_9_iii_R2
