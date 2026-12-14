import FormalConjectures.Wikipedia.MovingSofa


/-!
Reduction R3 for `MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area`.
-/

namespace OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R3

open MovingSofa
open scoped ENNReal

def H1 : Prop :=
  ambidextrousSofaConstant ≤ ENNReal.ofReal RomiksSofa.area

def H2 : Prop :=
  ENNReal.ofReal RomiksSofa.area ≤ ambidextrousSofaConstant

theorem main : H1 → H2 → type_of% @MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area := by
  intro hle hge
  exact le_antisymm hle hge

end OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R3
