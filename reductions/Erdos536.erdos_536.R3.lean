import FormalConjectures.ErdosProblems.«536»

/-!
# Unconditional `1 < ε` Discharge and Density Split at `1 / 2` for Erdős Problem 536 (`R3`)

Unconditionally proves `Erdos536.erdos_536` whenever `1 < ε` (for all `N ≥ 1`, any subset
`A ⊆ Finset.Icc 1 N` satisfies `A.card ≤ N < ε * N`, so the hypothesis is vacuous), and splits
`0 < ε ≤ 1` into `1 / 2 ≤ ε ≤ 1` (`H1`) and `0 < ε < 1 / 2` (`H2`).
-/

namespace OMA.R_Erdos536_erdos_536_R3

open Filter Finset

/-- High-density regime (`1 / 2 ≤ ε ≤ 1`) of Erdős Problem 536. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 / 2 ≤ ε → ε ≤ 1 → ∀ᶠ N in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → ε * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        ({a, b, c} : Finset ℕ).card = 3 ∧ a.lcm b = b.lcm c ∧ b.lcm c = a.lcm c

/-- Low-density regime (`0 < ε < 1 / 2`) of Erdős Problem 536. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ᶠ N in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → ε * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        ({a, b, c} : Finset ℕ).card = 3 ∧ a.lcm b = b.lcm c ∧ b.lcm c = a.lcm c

theorem main : H1 → H2 → type_of% @Erdos536.erdos_536 := by
  intro h1 h2 ε hε
  by_cases hgt1 : 1 < ε
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN A hsub hcard => ?_⟩
    exfalso
    have hle : A.card ≤ N := by
      have hc := Finset.card_le_card hsub
      simpa [Nat.card_Icc] using hc
    have hleR : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    nlinarith
  · have hle1 : ε ≤ 1 := le_of_not_gt hgt1
    by_cases hhalf : 1 / 2 ≤ ε
    · exact h1 ε hhalf hle1
    · exact h2 ε hε (lt_of_not_ge hhalf)

end OMA.R_Erdos536_erdos_536_R3
