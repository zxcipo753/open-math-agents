import OMAStatements.S_wp_generalized_riemann_hypothesis

/-!
# Modulus-1 Riemann Hypothesis (`N = 1`) vs. Higher-Modulus Dirichlet L-Functions (`2 ≤ N`) Split for `wp-generalized-riemann-hypothesis`

Separates the Generalized Riemann Hypothesis cleanly into:
- `H1`: modulus `N = 1` (the classical Riemann Hypothesis for the unique character modulo `1`);
- `H2`: all higher moduli `2 ≤ N`.
-/

namespace OMA.R_wp_generalized_riemann_hypothesis_R1

/-- Classical Riemann Hypothesis (`N = 1`). -/
def H1 : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Higher-modulus Generalized Riemann Hypothesis (`2 ≤ N`). -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem main : H1 → H2 → type_of% @OMA.S_wp_generalized_riemann_hypothesis.main := by
  intro h1 h2 N hN χ s h0 h1re hzero
  have hN1 : 1 ≤ N := NeZero.one_le
  by_cases hNeq1 : N = 1
  · subst hNeq1
    exact h1 χ s h0 h1re hzero
  · exact h2 N (by omega) χ s h0 h1re hzero

end OMA.R_wp_generalized_riemann_hypothesis_R1
