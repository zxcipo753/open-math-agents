import OMAStatements.S_arxiv_2002_12874
import Mathlib

/-!
# Separating D-Finiteness and Transcendence of the Dyck Symmetry Series (arxiv-2002.12874)

Splits the conjecture into its two independent structural components:
existence of an annihilating order-5 linear differential operator with polynomial
coefficients of degree at most 27 (D-finiteness) and non-algebraicity over `Polynomial Weight`.
-/

namespace OMA.R_arxiv_2002_12874_R2

open OMA.S_arxiv_2002_12874

/-- D-finiteness: `dyckSeries` satisfies a nontrivial order-5 linear ODE of degree at most 27. -/
def H1 : Prop :=
  ∃ a : Fin 6 → Polynomial Weight,
    a 5 ≠ 0 ∧ (∀ i, (a i).natDegree ≤ 27) ∧
    (∑ i : Fin 6, (a i).toPowerSeries *
      (fun f => PowerSeries.derivative Weight f)^[i.val] dyckSeries) = 0

/-- Transcendence: `dyckSeries` is not algebraic over `Polynomial Weight`. -/
def H2 : Prop :=
  ¬ ∃ p : Polynomial (Polynomial Weight),
    p ≠ 0 ∧ p.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2002_12874.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2002_12874_R2
