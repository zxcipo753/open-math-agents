import FormalConjectures.ErdosProblems.«87»

/-!
# Vertex-Order Split (`|V| ≤ 2 * k` vs. `2 * k < |V|`) for Erdős Problem 87 Part (i) (`R3`)

Splits graphs `G` of chromatic number `k` in `Erdos87.erdos_87.parts.i` into small-order graphs
(`Fintype.card V ≤ 2 * k`, `H1`) and larger-order graphs (`2 * k < Fintype.card V`, `H2`),
recombining via `filter_upwards`.
-/

open Filter

namespace OMA.R_Erdos87_erdos_87_parts_i_R3

/-- Small-order graphs (`|V| ≤ 2 * k`) with `χ(G) = k`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 2 * k →
      G.chromaticNumber = (k : ℕ∞) →
      (SimpleGraph.diagonalGraphRamsey G : ℝ) >
        (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)

/-- Larger-order graphs (`2 * k < |V|`) with `χ(G) = k`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 2 * k < Fintype.card V →
      G.chromaticNumber = (k : ℕ∞) →
      (SimpleGraph.diagonalGraphRamsey G : ℝ) >
        (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)

theorem main : H1 → H2 → type_of% @Erdos87.erdos_87.parts.i := by
  intro h1 h2 ε hε hε1
  filter_upwards [h1 ε hε hε1, h2 ε hε hε1] with k hk1 hk2 V _ G hchi
  by_cases hle : Fintype.card V ≤ 2 * k
  · exact hk1 V G hle hchi
  · exact hk2 V G (by omega) hchi

end OMA.R_Erdos87_erdos_87_parts_i_R3
