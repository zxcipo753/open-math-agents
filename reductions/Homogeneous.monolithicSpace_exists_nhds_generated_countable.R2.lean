import FormalConjectures.Paper.Homogenous

/-!
# Isolated-point and first-countable discharge, plus separability split for monolithic compacta

Reduces `Homogeneous.monolithicSpace_exists_nhds_generated_countable` (Arhangel'skii Problem 17) by:
1. Unconditionally discharging every space containing an isolated point (`IsOpen {x}`), since
   `𝓝 x = pure x` is countably generated.
2. Unconditionally discharging every `FirstCountableTopology X` space (from `Nonempty X`).
3. Splitting the remaining perfect (`∀ x, ¬ IsOpen {x}`), non-first-countable nonempty monolithic
   compact Hausdorff spaces into:
   * `H1`: Separable perfect monolithic compact Hausdorff spaces.
   * `H2`: Non-separable perfect monolithic compact Hausdorff spaces.
-/

namespace OMA.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R2

open TopologicalSpace Topology Filter Set

private lemma isCountablyGenerated_of_isOpen_singleton {X : Type} [TopologicalSpace X] {x : X}
    (hx : IsOpen ({x} : Set X)) : (𝓝 x).IsCountablyGenerated := by
  have hpure : 𝓝 x = pure x :=
    le_antisymm (Filter.le_pure_iff.mpr (hx.mem_nhds rfl)) (pure_le_nhds x)
  rw [hpure]
  infer_instance

/-- Separable, perfect, non-first-countable nonempty monolithic compact Hausdorff spaces have a
point of countable character. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Nonempty X → Homogeneous.MonolithicSpace X →
    (∀ x : X, ¬ IsOpen ({x} : Set X)) →
    ¬ FirstCountableTopology X →
    SeparableSpace X →
    ∃ x : X, (𝓝 x).IsCountablyGenerated

/-- Non-separable, perfect, non-first-countable nonempty monolithic compact Hausdorff spaces have
a point of countable character. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Nonempty X → Homogeneous.MonolithicSpace X →
    (∀ x : X, ¬ IsOpen ({x} : Set X)) →
    ¬ FirstCountableTopology X →
    ¬ SeparableSpace X →
    ∃ x : X, (𝓝 x).IsCountablyGenerated

theorem main : H1 → H2 → type_of% @Homogeneous.monolithicSpace_exists_nhds_generated_countable := by
  intro h1 h2 X t ht2 hcomp hne hmon
  let : TopologicalSpace X := t
  by_cases hiso : ∃ x : X, IsOpen ({x} : Set X)
  · obtain ⟨x, hx⟩ := hiso
    exact ⟨x, isCountablyGenerated_of_isOpen_singleton hx⟩
  · push Not at hiso
    by_cases hfc : FirstCountableTopology X
    · obtain ⟨x⟩ := hne
      exact ⟨x, hfc.nhds_generated_countable x⟩
    · by_cases hsep : SeparableSpace X
      · exact h1 X t ht2 hcomp hne hmon hiso hfc hsep
      · exact h2 X t ht2 hcomp hne hmon hiso hfc hsep

end OMA.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R2
