import FormalConjectures.ErdosProblems.«467»

/-!
# Even-vs-Odd Cutoff Split of Erdos Problem 467

Splits the eventual existence of a two-part prime partition covering `[1, x]` via a
congruence choice into even cutoffs `x` and odd cutoffs `x`.
-/

namespace OMA.R_Erdos467_erdos_467_R2

open Filter Erdos467

/-- Even cutoffs `x`. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop, Even x → ∃ residue : ℕ → ℕ, ∃ A B : Finset ℕ,
    PrimePartitionUpTo x A B ∧ CongruenceCover x residue A B

/-- Odd cutoffs `x`. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop, Odd x → ∃ residue : ℕ → ℕ, ∃ A B : Finset ℕ,
    PrimePartitionUpTo x A B ∧ CongruenceCover x residue A B

theorem main : H1 → H2 → type_of% @Erdos467.erdos_467 := by
  intro h1 h2
  filter_upwards [h1, h2] with x hx1 hx2
  rcases Nat.even_or_odd x with hev | hodd
  · exact hx1 hev
  · exact hx2 hodd

end OMA.R_Erdos467_erdos_467_R2
