import OMAStatements.S_arxiv_2106_11416

/-!
Reduction R1 for `arxiv-2106.11416`.

Splits the linear upper bound on planar point-mass equilibria by mass-count parity:
* `H1`: even number of masses `n ≥ 2`;
* `H2`: odd number of masses `n ≥ 1`.
-/

namespace OMA.R_arxiv_2106_11416_R2

open OMA.S_arxiv_2106_11416

/-- Linear bound on finite equilibria for even `n ≥ 2`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, ∀ n : ℕ, 1 ≤ n → Even n → ∀ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (m : Fin n → ℝ),
    (∀ i, 0 < m i) → (equilibria n z m).Finite →
      ((equilibria n z m).ncard : ℝ) ≤ C₁ * n

/-- Linear bound on finite equilibria for odd `n ≥ 1`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ n : ℕ, 1 ≤ n → Odd n → ∀ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (m : Fin n → ℝ),
    (∀ i, 0 < m i) → (equilibria n z m).Finite →
      ((equilibria n z m).ncard : ℝ) ≤ C₂ * n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_11416.main := by
  intro h1 h2
  rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩
  refine ⟨max C₁ C₂, fun n hn z m hm hfin => ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · exact (hC₁ n hn hev z m hm hfin).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Nat.cast_nonneg n))
  · exact (hC₂ n hn hodd z m hm hfin).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Nat.cast_nonneg n))

end OMA.R_arxiv_2106_11416_R2
