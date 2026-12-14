import OMAStatements.S_arxiv_2002_06221

/-!
# Reduction for arXiv:2002.06221

We split simultaneous Diophantine approximation on positive-dimensional affine subspaces `L`
by subspace dimension:
* `H1`: affine lines (`Module.finrank ℝ L.direction = 1`),
* `H2`: higher-dimensional affine subspaces (`2 ≤ Module.finrank ℝ L.direction`).
-/

namespace OMA.R_arxiv_2002_06221_R1

def H1 : Prop :=
  ∀ (d : ℕ) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    Module.finrank ℝ L.direction = 1 →
    ∀ ψ : ℕ+ → ℝ, (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
    MeasureTheory.Measure.hausdorffMeasure (1 : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ OMA.S_arxiv_2002_06221.Approximable ψ x} = 0

def H2 : Prop :=
  ∀ (d : ℕ) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    2 ≤ Module.finrank ℝ L.direction →
    ∀ ψ : ℕ+ → ℝ, (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
    MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ L.direction : ℝ)
      {x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) | ¬ OMA.S_arxiv_2002_06221.Approximable ψ x} = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2002_06221.main := by
  intro h1 h2 d L hpos ψ hψpos hanti hdiv
  by_cases hdim1 : Module.finrank ℝ L.direction = 1
  · have hcast : (Module.finrank ℝ L.direction : ℝ) = 1 := by exact_mod_cast hdim1
    rw [hcast]
    exact h1 d L hdim1 ψ hψpos hanti hdiv
  · exact h2 d L (by omega) ψ hψpos hanti hdiv

end OMA.R_arxiv_2002_06221_R1
