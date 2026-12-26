import OMAStatements.S_opg_hamiltonicity_of_cayley_graphs

/-!
# Abelian vs. Non-Abelian Split for Hamiltonicity of Cayley Graphs

Splits Hamiltonicity of connected finite Cayley graphs of order at least `3` into:
1. `H1`: Abelian groups (`∀ a b : G, a * b = b * a`).
2. `H2`: Non-abelian groups (`∃ a b : G, a * b ≠ b * a`).
-/

namespace OMA.R_opg_hamiltonicity_of_cayley_graphs_R2

open OMA.S_opg_hamiltonicity_of_cayley_graphs

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    (∀ a b : G, a * b = b * a) →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (cayley S).IsHamiltonian

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    (∃ a b : G, a * b ≠ b * a) →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (cayley S).IsHamiltonian

theorem main : H1 → H2 → type_of% @OMA.S_opg_hamiltonicity_of_cayley_graphs.main := by
  intro h1 h2 G _ _ _ hcard S hgen
  by_cases hab : ∀ a b : G, a * b = b * a
  · exact h1 G hcard hab S hgen
  · push Not at hab
    exact h2 G hcard hab S hgen

end OMA.R_opg_hamiltonicity_of_cayley_graphs_R2
