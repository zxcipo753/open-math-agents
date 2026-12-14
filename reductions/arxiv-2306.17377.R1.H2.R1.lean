import OMAReductions.R_arxiv_2306_17377_R1

/-!
# Separate the two symmetry classes of the linearized equation

The primary branch already controls the even co-periodic kernel away
from the flat endpoint. The complementary sector changes sign after one
wavelength. Punctured neighborhoods in these two sectors give a finite
cover argument that does not require a global analytic parameter.
-/

namespace OMA.R_arxiv_2306_17377_R1_H2_R1

open Filter Set OMA.S_arxiv_2306_17377
open scoped ContDiff Topology

/-- A speed extremum forces a singularity in the co-periodic problem. -/
def H1 : Prop :=
  ∀ b, IsPrimary b → ∀ t > 0, IsSpeedTurningPoint b t → ¬ OMA.S_arxiv_2306_17377.IsRegular (b t)

/-- The doubling mode exists without a simultaneous even co-periodic kernel. -/
def H2 : Prop :=
  let mode := fun w : Wave =>
    ∃ f : Profiles, f ≠ 0 ∧ ContDiff ℝ ∞ (profile f) ∧
      (∀ u, profile f (u + wavelength) = -profile f u) ∧
      ∀ u, linearized w f u = 0
  ∀ b, IsPrimary b → ∀ t > 0, IsPeriodDoubling (b t) →
    mode (b t) ∧ OMA.S_arxiv_2306_17377.IsRegular (b t)

/-- Spectral isolation in the antiperiodic sector, including at zero. -/
def H3 : Prop :=
  let mode := fun w : Wave =>
    ∃ f : Profiles, f ≠ 0 ∧ ContDiff ℝ ∞ (profile f) ∧
      (∀ u, profile f (u + wavelength) = -profile f u) ∧
      ∀ u, linearized w f u = 0
  ∀ b, IsPrimary b → ∀ t ≥ 0, ∀ᶠ u in 𝓝 t, 0 < u → u ≠ t → ¬ mode (b u)

/-- Small nonflat waves are regular in the even co-periodic sector. -/
def H4 : Prop :=
  ∀ b, IsPrimary b → ∀ᶠ u in 𝓝 (0 : ℝ), 0 < u → OMA.S_arxiv_2306_17377.IsRegular (b u)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2306_17377_R1.H2 := by
  intro speed doubling isolated small b hb
  let S := {t : ℝ | 0 < t ∧ IsSpeedTurningPoint b t}
  let D := {t : ℝ | 0 < t ∧ IsPeriodDoubling (b t)}
  change Disjoint S D ∧ ∀ R : ℝ, ((S ∪ D) ∩ Iic R).Finite
  refine ⟨Set.disjoint_left.mpr (fun {t} hs hd =>
    speed b hb t hs.1 hs.2 (doubling b hb t hd.1 hd.2).2), ?_⟩
  intro R
  have regular (t : ℝ) (ht : 0 ≤ t) :
      ∀ᶠ u in 𝓝 t, 0 < u → u ≠ t → OMA.S_arxiv_2306_17377.IsRegular (b u) := by
    rcases ht.eq_or_lt with he | hp
    · subst t
      filter_upwards [small b hb] with u hu using fun h _ => hu h
    obtain ⟨a, c, ε, _, ha, hc, _, hreg, _⟩ := hb.2.2.2.2.2 t hp
    filter_upwards [Ioo_mem_nhds ha hc] with u hu using fun _ => hreg u hu
  let U := fun t : ℝ => {u : ℝ | u ∈ S ∪ D → u = t}
  have cover : ∀ t ∈ Icc (0 : ℝ) R, U t ∈ 𝓝 t := by
    intro t ht
    change ∀ᶠ u in 𝓝 t, u ∈ S ∪ D → u = t
    filter_upwards [regular t ht.1, isolated b hb t ht.1] with u hr hi
    intro hu
    by_contra hne
    rcases hu with hs | hd
    · exact speed b hb u hs.1 hs.2 (hr hs.1 hne)
    · exact hi hd.1 hne (doubling b hb u hd.1 hd.2).1
  obtain ⟨T, _, hT⟩ := isCompact_Icc.elim_nhds_subcover U cover
  refine T.finite_toSet.subset ?_
  rintro u ⟨hu, hR⟩
  have hp : 0 < u := hu.elim (fun h => h.1) (fun h => h.1)
  obtain ⟨t, ht, hut⟩ := Set.mem_iUnion₂.mp (hT ⟨hp.le, hR⟩)
  exact (show u = t from hut hu).symm ▸ ht

end OMA.R_arxiv_2306_17377_R1_H2_R1
