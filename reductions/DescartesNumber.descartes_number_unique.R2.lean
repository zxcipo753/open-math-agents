import FormalConjectures.Wikipedia.DescartesNumber

/-!
# Cubefree vs Non-Cubefree Split of Descartes Number Uniqueness

Splits uniqueness of Descartes's spoof odd perfect number `198585576189` into cubefree
Descartes numbers (`Powerfree 3 n`) and Descartes numbers divisible by a prime cube
(`¬ Powerfree 3 n`).
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R2

open DescartesNumber

/-- Uniqueness among cubefree Descartes numbers (`Powerfree 3 n`). -/
def H1 : Prop :=
  ∀ n : ℕ, IsDescartesNumber n → Powerfree 3 n → n = descartesExample

/-- Nonexistence of non-cubefree Descartes numbers (`¬ Powerfree 3 n`). -/
def H2 : Prop :=
  ∀ n : ℕ, IsDescartesNumber n → ¬ Powerfree 3 n → n = descartesExample

theorem main : H1 → H2 → type_of% @DescartesNumber.descartes_number_unique := by
  intro h1 h2 n hn
  by_cases hcf : Powerfree 3 n
  · exact h1 n hn hcf
  · exact h2 n hn hcf

end OMA.R_DescartesNumber_descartes_number_unique_R2
