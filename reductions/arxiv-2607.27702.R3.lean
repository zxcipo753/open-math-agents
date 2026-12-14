import OMAStatements.S_arxiv_2607_27702
import Mathlib

/-!
# Three-Way Ring-Characterization Split for MacMahon Quasi-Modular Forms (arxiv-2607.27702)

Decomposes the ring isomorphism characterization into three independent assertions:
quasi-modularity of MacMahon series (`H1`), integrality of their coefficients (`H2`), and
generation of all integral quasi-modular forms by the MacMahon subring (`H3`).
-/

namespace OMA.R_arxiv_2607_27702_R3

open OMA.S_arxiv_2607_27702

/-- Every element of the MacMahon subring lies in `ℚ[E₂, E₄, E₆]`. -/
def H1 : Prop :=
  ∀ f : PowerSeries ℚ,
    f ∈ Subring.closure (Set.range (fun r : ℕ => macMahon (r + 1))) →
      f ∈ Algebra.adjoin ℚ {eisenstein 1 (-24), eisenstein 3 240, eisenstein 5 (-504)}

/-- Every element of the MacMahon subring has integer coefficients. -/
def H2 : Prop :=
  ∀ f : PowerSeries ℚ,
    f ∈ Subring.closure (Set.range (fun r : ℕ => macMahon (r + 1))) →
      ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n f = (z : ℚ)

/-- Every integral quasi-modular form in `ℚ[E₂, E₄, E₆]` belongs to the MacMahon subring. -/
def H3 : Prop :=
  ∀ f : PowerSeries ℚ,
    f ∈ Algebra.adjoin ℚ {eisenstein 1 (-24), eisenstein 3 240, eisenstein 5 (-504)} →
    (∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n f = (z : ℚ)) →
      f ∈ Subring.closure (Set.range (fun r : ℕ => macMahon (r + 1)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2607_27702.main := by
  intro h1 h2 h3 f
  exact ⟨fun hf => ⟨h1 f hf, h2 f hf⟩, fun ⟨hadj, hint⟩ => h3 f hadj hint⟩

end OMA.R_arxiv_2607_27702_R3
