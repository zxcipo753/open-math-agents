import OMAStatements.S_arxiv_2603_24915

/-!
Reduction R2 for `arxiv-2603.24915`.

Decomposes the coprime-reduction prime-counting conjecture for non-CM non-isogenous elliptic curves:
* `H1`: nonnegativity of the coprimality constant `C ≥ 0`;
* `H2`: asymptotic density `primeCount / (C * x / log x) → 1` when `C > 0`;
* `H3`: boundedness of `primeCount` when `C = 0`.
-/

namespace OMA.R_arxiv_2603_24915_R2

open Filter WeierstrassCurve OMA.S_arxiv_2603_24915
open scoped BigOperators Topology

/-- Nonnegativity of `coprimalityConstant E₁ E₂`. -/
def H1 : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
    E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
    IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
    0 ≤ coprimalityConstant E₁ E₂

/-- Asymptotic prime count when `coprimalityConstant E₁ E₂ > 0`. -/
def H2 : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
    E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
    IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
    0 < coprimalityConstant E₁ E₂ →
      Tendsto (fun x : ℝ => primeCount E₁ E₂ x / (coprimalityConstant E₁ E₂ * (x / Real.log x)))
        atTop (𝓝 1)

/-- Boundedness of `primeCount E₁ E₂` when `coprimalityConstant E₁ E₂ = 0`. -/
def H3 : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
    E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
    IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
    coprimalityConstant E₁ E₂ = 0 →
      ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x → primeCount E₁ E₂ x ≤ B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2603_24915.main := by
  intro h1 h2 h3 E₁ E₂ _ _ hj1 hj2 hiso
  exact ⟨h1 E₁ E₂ hj1 hj2 hiso, h2 E₁ E₂ hj1 hj2 hiso, h3 E₁ E₂ hj1 hj2 hiso⟩

end OMA.R_arxiv_2603_24915_R2
