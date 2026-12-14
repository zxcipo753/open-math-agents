import FormalConjectures.ErdosProblems.«1108»

/-!
# Reduction for Erdős Problem 1108, Part (ii)

We decompose the set of powerful factorial sums into its two classical structural classes:
* `H1`: perfect-square factorial sums (`IsSquare a`),
* `H2`: non-square powerful factorial sums (`¬ IsSquare a`).
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_ii_R2

def H1 : Prop :=
  { a ∈ Erdos1108.FactorialSums | a.Powerful ∧ IsSquare a }.Finite

def H2 : Prop :=
  { a ∈ Erdos1108.FactorialSums | a.Powerful ∧ ¬ IsSquare a }.Finite

theorem main : H1 → H2 → type_of% @Erdos1108.erdos_1108.parts.ii := by
  intro h1 h2
  apply (h1.union h2).subset
  intro a ⟨hmem, hpow⟩
  by_cases hsq : IsSquare a
  · exact Or.inl ⟨hmem, hpow, hsq⟩
  · exact Or.inr ⟨hmem, hpow, hsq⟩

end OMA.R_Erdos1108_erdos_1108_parts_ii_R2
