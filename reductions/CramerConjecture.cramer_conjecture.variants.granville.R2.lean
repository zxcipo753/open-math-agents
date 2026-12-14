import FormalConjectures.Wikipedia.CramerConjecture

/-!
# Reduce the Cramér–Granville conjecture via non-negativity of `cramerRatio` to the Cramér `1`-threshold and Granville's `(1, 2e^{-γ})` refinement

Proves unconditionally that `0 ≤ cramerRatio n` for every `n : ℕ` (discharging all `c ≤ 0`
directly), and splits the remaining range `0 < c < 2 * exp(-γ)` at the classical Cramér threshold
into `0 < c ≤ 1` (`H1`, Cramér lower bound `limsup ≥ 1`) and `1 < c < 2 * exp(-γ)` (`H2`,
Granville's strict refinement above `1`).
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R2

open Filter CramerConjecture

private theorem cramerRatio_nonneg (n : ℕ) : 0 ≤ cramerRatio n := by
  unfold cramerRatio
  positivity

/-- Cramér lower-bound regime: for every `ε > 0`, `cramerRatio n ≥ 1 - ε` holds for infinitely
many `n`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in Filter.atTop, 1 - ε ≤ cramerRatio n

/-- Granville refinement regime: for every `1 < c < 2 * exp(-γ)`, `cramerRatio n ≥ c` holds for
infinitely many `n`. -/
def H2 : Prop :=
  ∀ c : ℝ, 1 < c → c < 2 * Real.exp (-Real.eulerMascheroniConstant) →
    ∃ᶠ n : ℕ in Filter.atTop, c ≤ cramerRatio n

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture.variants.granville := by
  intro h1 h2 c hc
  by_cases hc0 : c ≤ 0
  · exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun n =>
      le_trans hc0 (cramerRatio_nonneg n))
  · push Not at hc0
    by_cases hc1 : c ≤ 1
    · by_cases hlt1 : c < 1
      · have hfreq := h1 (1 - c) (by linarith)
        refine hfreq.mono fun n hn => by linarith
      · have heq1 : c = 1 := le_antisymm hc1 (not_lt.mp hlt1)
        subst heq1
        have hmid : (1 : ℝ) < (1 + 2 * Real.exp (-Real.eulerMascheroniConstant)) / 2 := by linarith
        have htop : (1 + 2 * Real.exp (-Real.eulerMascheroniConstant)) / 2 <
            2 * Real.exp (-Real.eulerMascheroniConstant) := by linarith
        exact (h2 _ hmid htop).mono fun n hn => le_trans hmid.le hn
    · exact h2 c (not_le.mp hc1) hc

end OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R2
