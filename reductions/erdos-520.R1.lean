import OMAStatements.S_erdos_520

/-!
# Reduction for Erdős Problem 520

We split the almost-sure law of the iterated logarithm for the Rademacher partial-sum ratio
into two stages using the canonical infimum `sInf` of admissible almost-sure upper LIL constants:
* `H1`: positivity and attainment of the canonical upper LIL constant,
* `H2`: the matching almost-sure `limsup` lower bound at that canonical constant.
-/

namespace OMA.R_erdos_520_R1

open Filter

def H1 : Prop :=
  let cStar : ℝ := sInf { c : ℝ | 0 ≤ c ∧
    ∀ᵐ ω ∂OMA.S_erdos_520.coins, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, OMA.S_erdos_520.ratio ω N ≤ c + ε }
  0 < cStar ∧
  ∀ᵐ ω ∂OMA.S_erdos_520.coins, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, OMA.S_erdos_520.ratio ω N ≤ cStar + ε

def H2 : Prop :=
  let cStar : ℝ := sInf { c : ℝ | 0 ≤ c ∧
    ∀ᵐ ω ∂OMA.S_erdos_520.coins, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, OMA.S_erdos_520.ratio ω N ≤ c + ε }
  0 < cStar →
  (∀ᵐ ω ∂OMA.S_erdos_520.coins, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, OMA.S_erdos_520.ratio ω N ≤ cStar + ε) →
  ∀ᵐ ω ∂OMA.S_erdos_520.coins, ∀ ε : ℝ, 0 < ε →
    ∃ᶠ N : ℕ in atTop, cStar - ε ≤ OMA.S_erdos_520.ratio ω N

theorem main : H1 → H2 → type_of% @OMA.S_erdos_520.main := by
  intro h1 h2
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  obtain ⟨hcpos, hup⟩ := h1
  have hlo := h2 hcpos hup
  refine ⟨_, hcpos, ?_⟩
  filter_upwards [hup, hlo] with ω hωu hωl ε hε
  exact ⟨hωu ε hε, hωl ε hε⟩

end OMA.R_erdos_520_R1
