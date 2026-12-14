import OMAStatements.S_arxiv_2301_09804

/-!
# Positivity vs. Linear-Growth Bound Reduction for `arxiv-2301.09804`

Splits the tensor-power asymptotic conjecture in characteristic `p` into its two distinct
components:
- `H1`: strict positivity `0 < cconst ρ p` whenever `1 ≤ d ρ p 1`,
- `H2`: linear-growth upper bound `Real.log ((cconst ρ p)⁻¹) ≤ C * delta ρ p` conditional on
  `0 < cconst ρ p` with a constant `C` depending only on `p`.
-/

open Filter OMA.S_arxiv_2301_09804

namespace OMA.R_arxiv_2301_09804_R1

/-- Positivity of `c(V)` whenever `V` has an indecomposable summand of nonzero dimension mod `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
      (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V),
      1 ≤ d ρ p 1 → 0 < cconst ρ p

/-- Uniform linear upper bound `log (c(V)⁻¹) ≤ C * δ(V)` given `0 < c(V)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ C : ℝ,
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
      (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V),
      1 ≤ d ρ p 1 → 0 < cconst ρ p →
        Real.log ((cconst ρ p)⁻¹) ≤ C * delta ρ p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2301_09804.main := by
  intro h1 h2 p hp
  obtain ⟨C, hC⟩ := h2 p hp
  refine ⟨C, fun k _ _ _ G _ V _ _ _ ρ hd => ?_⟩
  have hpos := h1 p hp k G V ρ hd
  exact ⟨hpos, hC k G V ρ hd hpos⟩

end OMA.R_arxiv_2301_09804_R1
