import OMAStatements.S_mo_104444

/-!
# Reduce mo-104444 by splitting composite moduli into even, odd prime-power, and odd multi-prime regimes

Splits the uniform constant `C > 0` for small 5-term geometric progressions with nonzero Hankel
determinant modulo composite `N` into even composite moduli (`H1`), odd composite prime powers
(`H2`), and odd composite integers with at least two distinct prime factors (`H3`), combining the
three constants via `max`.
-/

namespace OMA.R_mo_104444_R4

open OMA.S_mo_104444

/-- Uniform Hankel-nondegenerate geometric progression bound for even composite moduli. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → Even N →
    ∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, ((a i : ℤ) : ZMod N) = c * m ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0

/-- Uniform Hankel-nondegenerate geometric progression bound for odd composite prime powers. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → Odd N → IsPrimePow N →
    ∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, ((a i : ℤ) : ZMod N) = c * m ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0

/-- Uniform Hankel-nondegenerate geometric progression bound for odd non-prime-power composites. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ¬ N.Prime → Odd N → ¬ IsPrimePow N →
    ∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, ((a i : ℤ) : ZMod N) = c * m ^ (i : ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧ hankelDet a ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_104444.main := by
  intro h1 h2 h3
  rcases h1 with ⟨C₁, hC₁, hh1⟩
  rcases h2 with ⟨C₂, hC₂, hh2⟩
  rcases h3 with ⟨C₃, hC₃, hh3⟩
  refine ⟨max C₁ (max C₂ C₃), lt_of_lt_of_le hC₁ (le_max_left _ _), fun N hN hnp => ?_⟩
  have hpow : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rcases Nat.even_or_odd N with hev | hodd
  · rcases hh1 N hN hnp hev with ⟨a, hgp, hbd, hdet⟩
    exact ⟨a, hgp, fun i => le_trans (hbd i) (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow), hdet⟩
  · by_cases hpp : IsPrimePow N
    · rcases hh2 N hN hnp hodd hpp with ⟨a, hgp, hbd, hdet⟩
      exact ⟨a, hgp, fun i => le_trans (hbd i)
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hpow), hdet⟩
    · rcases hh3 N hN hnp hodd hpp with ⟨a, hgp, hbd, hdet⟩
      exact ⟨a, hgp, fun i => le_trans (hbd i)
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hpow), hdet⟩

end OMA.R_mo_104444_R4
