import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R1

/-!
# Perfectness, infinitude, and Arhangel'skii first-countability split for ω-monolithic compacta

Refines `OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1.H2` by proving unconditionally that
every non-separable homogeneous compact Hausdorff space `X`:
1. Is infinite (`¬ Finite X`), since every finite topological space is separable.
2. Has no isolated points (`∀ x : X, ¬ IsOpen ({x} : Set X)`): by homogeneity, a single isolated
   point would force `DiscreteTopology X`, making compact `X` finite and hence separable.
3. Splits the remaining frontier into:
   * `H1`: First-countable non-separable homogeneous ω-monolithic compacta (covered by
     Arhangel'skii's theorem `|X| ≤ 𝔠`).
   * `H2`: Non-first-countable, non-separable homogeneous ω-monolithic compacta.
-/

namespace OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R2

open TopologicalSpace Topology
open scoped Cardinal

private lemma infinite_and_perfect_of_nonseparable_homogeneous_compact (X : Type)
    [TopologicalSpace X] [CompactSpace X] (hhom : Homogeneous.HomogeneousSpace X)
    (hnonsep : ¬ SeparableSpace X) :
    ¬ Finite X ∧ (∀ x : X, ¬ IsOpen ({x} : Set X)) := by
  have hinf : ¬ Finite X := by
    intro hfin
    have : Finite X := hfin
    exact hnonsep inferInstance
  refine ⟨hinf, fun x hx => ?_⟩
  have hall : ∀ y : X, IsOpen ({y} : Set X) := by
    intro y
    obtain ⟨f, hfx⟩ := hhom.exists_equiv x y
    have hpre : f.symm ⁻¹' {x} = {y} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have := congrArg f h
        simpa [hfx] using this
      · rintro rfl
        rw [← hfx, f.symm_apply_apply]
    rw [← hpre]
    exact hx.preimage f.symm.continuous
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr hall
  exact hinf (Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete)

/-- Arhangel'skii's first-countable case (`FirstCountableTopology X`): every first-countable
non-separable homogeneous ω-monolithic compact Hausdorff space has cardinality at most `𝔠`. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    ¬ Finite X → (∀ x : X, ¬ IsOpen ({x} : Set X)) →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → FirstCountableTopology X → #X ≤ 𝔠

/-- Open non-first-countable frontier: non-first-countable, non-separable, perfect infinite
homogeneous ω-monolithic compact Hausdorff spaces have cardinality at most `𝔠`. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    ¬ Finite X → (∀ x : X, ¬ IsOpen ({x} : Set X)) →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → ¬ FirstCountableTopology X → #X ≤ 𝔠

theorem main : H1 → H2 →
    OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1.H2 := by
  intro h1 h2 X t ht2 hcomp hhom hmon hnonsep
  let : TopologicalSpace X := t
  have : CompactSpace X := hcomp
  obtain ⟨hinf, hperf⟩ :=
    infinite_and_perfect_of_nonseparable_homogeneous_compact X hhom hnonsep
  by_cases hfc : FirstCountableTopology X
  · exact h1 X t ht2 hcomp hinf hperf hhom hmon hnonsep hfc
  · exact h2 X t ht2 hcomp hinf hperf hhom hmon hnonsep hfc

end OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R2
