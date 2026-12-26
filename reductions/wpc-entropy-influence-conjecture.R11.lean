import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Near-Balanced vs. Strongly-Biased Split for the Entropy-Influence Conjecture

Splits Friedgut-Kalai's entropy-influence conjecture by the absolute mean `|fourier f ∅|`:
1. `H1`: Near-balanced Boolean functions (`|fourier f ∅| ≤ 1 / 2`).
2. `H2`: Strongly biased Boolean functions (`1 / 2 < |fourier f ∅|`).

Because `totalInfluence f ≥ 0` for every Boolean function `f`, taking `max C1 C2` combines the two
universal constants directly.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R11

open OMA.S_wpc_entropy_influence_conjecture

private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ totalInfluence f := by
  unfold totalInfluence
  exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    |fourier f ∅| ≤ (1 : ℝ) / 2 →
    spectralEntropy f ≤ C * totalInfluence f

def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (1 : ℝ) / 2 < |fourier f ∅| →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 C2, fun n f => ?_⟩
  have hI : 0 ≤ totalInfluence f := totalInfluence_nonneg f
  by_cases hbal : |fourier f ∅| ≤ (1 : ℝ) / 2
  · exact le_trans (hC1 n f hbal) (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hI)
  · push Not at hbal
    exact le_trans (hC2 n f hbal) (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hI)

end OMA.R_wpc_entropy_influence_conjecture_R11
