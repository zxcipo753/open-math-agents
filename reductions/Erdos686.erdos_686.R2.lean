import FormalConjectures.ErdosProblems.«686»

/-!
# Unconditional Triangular-Number Solution and Square vs. Non-Square Split for Erdős Problem 686 (`R2`)

Unconditionally proves `Erdos686.erdos_686` for every triangular number
`N = (m + 1) * (m + 2) / 2` with `2 ≤ m` by taking `k = 2`, `n = 0`, and `m = m`:
`((m + 1) * (m + 2)) / (1 * 2) = N`.

Splits the remaining non-triangular integers `N ≥ 2` into squares (`H1`) and non-squares (`H2`).
-/

namespace OMA.R_Erdos686_erdos_686_R2

/-- Square non-triangular integers `N ≥ 2` in Erdős Problem 686. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → IsSquare N → (∀ m : ℕ, 2 ≤ m → 2 * N ≠ (m + 1) * (m + 2)) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ)

/-- Non-square non-triangular integers `N ≥ 2` in Erdős Problem 686. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ¬ IsSquare N → (∀ m : ℕ, 2 ≤ m → 2 * N ≠ (m + 1) * (m + 2)) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ)

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686 := by
  intro h1 h2 N hN
  by_cases htri : ∃ m : ℕ, 2 ≤ m ∧ 2 * N = (m + 1) * (m + 2)
  · rcases htri with ⟨m, hm2, heq⟩
    refine ⟨2, le_rfl, 0, m, by omega, ?_⟩
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    have heqQ : (2 : ℚ) * (N : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) := by exact_mod_cast heq
    push_cast
    linarith
  · have hntri : ∀ m : ℕ, 2 ≤ m → 2 * N ≠ (m + 1) * (m + 2) := fun m hm h => htri ⟨m, hm, h⟩
    by_cases hsq : IsSquare N
    · exact h1 N hN hsq hntri
    · exact h2 N hN hsq hntri

end OMA.R_Erdos686_erdos_686_R2
