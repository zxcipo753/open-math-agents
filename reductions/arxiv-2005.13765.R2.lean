import OMAStatements.S_arxiv_2005_13765

/-!
# Reduction for arXiv:2005.13765

We decouple the Breit–Wigner resonance-series characterization of compactly supported
super-exponential potentials into its two implications:
* `H1`: summability of the Breit–Wigner series implies compact support,
* `H2`: compact support implies summability of the Breit–Wigner series.
-/

namespace OMA.R_arxiv_2005_13765_R2

open MeasureTheory

def H1 : Prop :=
  ∀ V : ℝ → ℂ, AEStronglyMeasurable V volume → OMA.S_arxiv_2005_13765.SuperExponential V →
    Summable (OMA.S_arxiv_2005_13765.breitWignerTerm V) →
    OMA.S_arxiv_2005_13765.CompactlySupported V

def H2 : Prop :=
  ∀ V : ℝ → ℂ, AEStronglyMeasurable V volume → OMA.S_arxiv_2005_13765.SuperExponential V →
    OMA.S_arxiv_2005_13765.CompactlySupported V →
    Summable (OMA.S_arxiv_2005_13765.breitWignerTerm V)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2005_13765.main := by
  intro h1 h2 V hmeas hsup
  exact ⟨h1 V hmeas hsup, h2 V hmeas hsup⟩

end OMA.R_arxiv_2005_13765_R2
