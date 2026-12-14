import FormalConjectures.Wikipedia.DiophantineTuple

/-!
# Explicit Indexed 7-Tuple Reduction for Rational Diophantine 7-Tuples (`R2`)

Reduces `DiophantineTuple.rational_7_tuple` to an explicit `Fin 7 → ℚ` witness:
- `H1`: Bridge: any injective `f : Fin 7 → ℚ` such that `f i * f j + 1` is a rational square for
  all `i ≠ j` gives `IsRationalDiophantineTuple (Finset.univ.image f)`.
- `H2`: Existence of an injective `f : Fin 7 → ℚ` with `∀ i j, i ≠ j → ∃ r : ℚ, f i * f j + 1 = r ^ 2`.

Unconditionally proves `(Finset.univ.image f).card = 7` from `Function.Injective f`.
-/

namespace OMA.R_DiophantineTuple_rational_7_tuple_R2

open DiophantineTuple

/-- Bridge from an indexed `Fin 7 → ℚ` Diophantine 7-tuple to `IsRationalDiophantineTuple`. -/
def H1 : Prop :=
  ∀ f : Fin 7 → ℚ, Function.Injective f →
    (∀ i j : Fin 7, i ≠ j → ∃ r : ℚ, f i * f j + 1 = r ^ 2) →
    IsRationalDiophantineTuple (Finset.univ.image f)

/-- Existence of seven distinct rationals whose pairwise products plus one are rational squares. -/
def H2 : Prop :=
  ∃ f : Fin 7 → ℚ, Function.Injective f ∧
    ∀ i j : Fin 7, i ≠ j → ∃ r : ℚ, f i * f j + 1 = r ^ 2

theorem main : H1 → H2 → type_of% @DiophantineTuple.rational_7_tuple := by
  intro h1 h2
  rcases h2 with ⟨f, hinj, hsq⟩
  refine ⟨Finset.univ.image f, h1 f hinj hsq, ?_⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end OMA.R_DiophantineTuple_rational_7_tuple_R2
