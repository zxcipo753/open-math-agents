import FormalConjectures.Paper.Homogenous

/-!
Unconditionally discharges all finite Hausdorff spaces (which carry the discrete topology and
are therefore first-countable) and splits infinite spaces by separability (`SeparableSpace X`
vs `¬ SeparableSpace X`).
-/

namespace OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R2

open TopologicalSpace Homogeneous

/-- Infinite separable homogeneous countably monolithic compact Hausdorff spaces. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], Infinite X → SeparableSpace X →
    T2Space X → CompactSpace X → Homogeneous.HomogeneousSpace X → CountablyMonolithicSpace X →
    FirstCountableTopology X

/-- Infinite non-separable homogeneous countably monolithic compact Hausdorff spaces. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], Infinite X → ¬ SeparableSpace X →
    T2Space X → CompactSpace X → Homogeneous.HomogeneousSpace X → CountablyMonolithicSpace X →
    FirstCountableTopology X

theorem main : H1 → H2 →
    type_of% @Homogeneous.firstCountableTopology_of_countablyMonolithicSpace := by
  intro h1 h2 X instT hT2 hComp hHom hMono
  let _ := instT
  let _ := hT2
  by_cases hfin : Finite X
  · have _ := hfin
    infer_instance
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    by_cases hsep : SeparableSpace X
    · exact h1 X inferInstance hsep hT2 hComp hHom hMono
    · exact h2 X inferInstance hsep hT2 hComp hHom hMono

end OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R2
