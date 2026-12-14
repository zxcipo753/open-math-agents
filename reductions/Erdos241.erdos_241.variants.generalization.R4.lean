import FormalConjectures.ErdosProblems.«241»

/-!
# Reduction for Erdős Problem 241 (Bose–Chowla Generalization)

We split `r ≥ 2` cleanly along the classical solved/open boundary:
* `H1`: the Sidon case `r = 2` (`BoseChowlaConjecture 2`, classically proved via Singer),
* `H2`: the open higher-order `B_r` regime `r ≥ 3`.
-/

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R4

def H1 : Prop :=
  Erdos241.BoseChowlaConjecture 2

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → Erdos241.BoseChowlaConjecture r

theorem main : H1 → H2 → type_of% @Erdos241.erdos_241.variants.generalization := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h1
  · exact h2 r (by omega)

end OMA.R_Erdos241_erdos_241_variants_generalization_R4
