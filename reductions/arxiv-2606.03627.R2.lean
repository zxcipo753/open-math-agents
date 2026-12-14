import OMAStatements.S_arxiv_2606_03627
import Mathlib

/-!
# Mod-4 Prime Splitting for Finite-Field Sphere Restriction Exponents (arxiv-2606.03627)

Splits odd primes `p > 2` according to whether `-1` is a square in `𝔽_p` (`p ≡ 1 mod 4` vs
`p ≡ 3 mod 4`), combining their asymptotic thresholds via `p₀ = max p₁ p₂`.
-/

namespace OMA.R_arxiv_2606_03627_R2

open OMA.S_arxiv_2606_03627

/-- Asymptotic convergence along primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ p₁ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 < p → p % 4 = 1 → p₁ ≤ p → ∀ theta : ℝ, 0 ≤ theta → theta ≤ 4 →
      |worstExponent p theta - flatExponent theta| < e

/-- Asymptotic convergence along primes `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ p₂ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 < p → p % 4 = 3 → p₂ ≤ p → ∀ theta : ℝ, 0 ≤ theta → theta ≤ 4 →
      |worstExponent p theta - flatExponent theta| < e

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_03627.main := by
  intro h1 h2 e he
  rcases h1 e he with ⟨p₁, hp1⟩
  rcases h2 e he with ⟨p₂, hp2⟩
  refine ⟨max p₁ p₂, fun p hp hgt hle theta ht0 ht4 => ?_⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with hm1 | hm3
  · exact hp1 p hp hgt hm1 (le_trans (le_max_left _ _) hle) theta ht0 ht4
  · exact hp2 p hp hgt hm3 (le_trans (le_max_right _ _) hle) theta ht0 ht4

end OMA.R_arxiv_2606_03627_R2
