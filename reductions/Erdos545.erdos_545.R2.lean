import FormalConjectures.ErdosProblems.«545»

/-!
# Complete-Graph (`t = 0`) vs. Intermediate-Edge (`1 ≤ t < n`) Split for Erdős Problem 545 (`R2`)

Splits `Erdos545.erdos_545` into:
- `H1`: exact complete-graph edge counts (`t = 0`, `m = n.choose 2`),
- `H2`: intermediate edge counts (`1 ≤ t < n`, `m = n.choose 2 + t`).

Recombines the asymptotic thresholds via `max M₁ M₂` in `Filter.eventually_atTop`.
-/

namespace OMA.R_Erdos545_erdos_545_R2

open Filter Erdos545

/-- Complete-graph edge count regime (`t = 0`, `m = n.choose 2`) of Erdős Problem 545. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → m = n.choose 2 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, 0 < G.degree v) → G.edgeSet.ncard = m →
      SimpleGraph.diagonalGraphRamsey G ≤ SimpleGraph.diagonalGraphRamsey (knPlusTEdges n 0)

/-- Intermediate edge count regime (`1 ≤ t < n`, `m = n.choose 2 + t`) of Erdős Problem 545. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (n t : ℕ), 1 ≤ t → t < n → m = n.choose 2 + t →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, 0 < G.degree v) → G.edgeSet.ncard = m →
      SimpleGraph.diagonalGraphRamsey G ≤ SimpleGraph.diagonalGraphRamsey (knPlusTEdges n t)

theorem main : H1 → H2 → type_of% @Erdos545.erdos_545 := by
  intro h1 h2
  filter_upwards [h1, h2] with m hm1 hm2
  intro n t ht hm V _ G _ hdeg hedge
  by_cases ht0 : t = 0
  · subst ht0
    exact hm1 n ht (by simpa using hm) V G hdeg hedge
  · exact hm2 n t (by omega) ht hm V G hdeg hedge

end OMA.R_Erdos545_erdos_545_R2
