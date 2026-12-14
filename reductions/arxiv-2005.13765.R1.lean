import OMAStatements.S_arxiv_2005_13765

/-!
Reduction R1 for `arxiv-2005.13765`.

Decouples the Breit-Wigner summability characterization of compactly supported super-exponential
potentials into its two directions:
* `H1`: summability of `breitWignerTerm V` implies `CompactlySupported V`;
* `H2`: `CompactlySupported V` implies summability of `breitWignerTerm V`.
-/

namespace OMA.R_arxiv_2005_13765_R1

open MeasureTheory OMA.S_arxiv_2005_13765
open scoped BigOperators Topology

/-- Forward direction: Breit-Wigner summability forces compact support. -/
def H1 : Prop :=
  ∀ V : ℝ → ℂ, AEStronglyMeasurable V volume → SuperExponential V →
    Summable (breitWignerTerm V) → CompactlySupported V

/-- Reverse direction: compact support implies Breit-Wigner summability. -/
def H2 : Prop :=
  ∀ V : ℝ → ℂ, AEStronglyMeasurable V volume → SuperExponential V →
    CompactlySupported V → Summable (breitWignerTerm V)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2005_13765.main := by
  intro h1 h2 V hmeas hse
  exact ⟨h1 V hmeas hse, h2 V hmeas hse⟩

end OMA.R_arxiv_2005_13765_R1
