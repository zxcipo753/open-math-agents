import OMAStatements.S_mo_118128

/-!
# Reduce mo-118128 by splitting the four Hurwitz continued-fraction period conjectures

Splits the four-part conjunction into exponential Möbius transforms (`H1`), tangent transforms
(`H2`), rational exponents (`H3`), and rational multiples of `e` (`H4`).
-/

namespace OMA.R_mo_118128_R2

open OMA.S_mo_118128

/-- Hurwitz continued-fraction period structure for exponential transforms. -/
def H1 : Prop := ExponentialTransforms

/-- Hurwitz continued-fraction period structure for tangent transforms. -/
def H2 : Prop := TangentTransforms

/-- Hurwitz continued-fraction period structure for rational exponents of `e`. -/
def H3 : Prop := RationalExponents

/-- Hurwitz continued-fraction period structure for rational multiples of `e`. -/
def H4 : Prop := RationalMultiples

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_118128.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_mo_118128_R2
