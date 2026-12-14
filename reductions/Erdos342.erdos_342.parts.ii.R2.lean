import FormalConjectures.ErdosProblems.«342»

/-!
# Uniqueness and Single-Witness Periodicity Decomposition for Erdős 342 Part (ii) (`R2`)

Reduces the universal statement `Erdos342.erdos_342.parts.ii` over all `IsUlamSequence a` into:
- `H1`: Uniqueness of the Ulam sequence: any two sequences satisfying `IsUlamSequence` coincide.
- `H2`: Existence of a witness Ulam sequence whose first differences `a (n + 1) - a n` are
  eventually periodic.
-/

namespace OMA.R_Erdos342_erdos_342_parts_ii_R2

open Filter Erdos342

/-- Uniqueness of the Ulam sequence (`IsUlamSequence`). -/
def H1 : Prop :=
  ∀ a b : ℕ → ℕ, IsUlamSequence a → IsUlamSequence b → a = b

/-- Existence of an Ulam sequence with eventually periodic first differences. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ, IsUlamSequence a ∧
    ∃ p > 0, ∀ᶠ m in atTop, (a (m + p + 1) : ℤ) - (a (m + p) : ℤ) = (a (m + 1) : ℤ) - (a m : ℤ)

theorem main : H1 → H2 → type_of% @Erdos342.erdos_342.parts.ii := by
  intro h1 h2 a ha
  rcases h2 with ⟨b, hb, p, hp, hper⟩
  have hab : a = b := h1 a b ha hb
  subst hab
  exact ⟨p, hp, hper⟩

end OMA.R_Erdos342_erdos_342_parts_ii_R2
