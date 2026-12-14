import OMAStatements.S_arxiv_2605_09210
import Mathlib

namespace OMA.R_arxiv_2605_09210_R1

open OMA.S_arxiv_2605_09210

/-- Even-dimension GSV index gap: for even `n > 0` and a non-weighted-homogeneous isolated
hypersurface singularity, the cofactor colength drops by at least `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ (f : Ambient n → ℂ) (hf : AnalyticAt ℂ f 0),
    f 0 = 0 → fderiv ℂ f 0 = 0 →
    let equation := toGerm f hf
    let jacobian := Ideal.span (Set.range (partialGerm f hf))
    IsReduced (LocalRingAtZero n ⧸ Ideal.span {equation}) →
    Module.Finite ℂ (LocalRingAtZero n ⧸ jacobian) →
    equation ∉ jacobian →
    ∀ (v : Fin (n + 1) → Ambient n → ℂ) (hv : ∀ i, AnalyticAt ℂ (v i) 0),
      (∀ i, v i 0 = 0) →
      ∀ k : LocalRingAtZero n,
        let component := fun i => toGerm (v i) (hv i)
        let I := Ideal.span (Set.range component)
        Module.Finite ℂ (LocalRingAtZero n ⧸ I) →
        (∑ i, component i * partialGerm f hf i) = k * equation →
        colength (I ⊔ Ideal.span {k}) + 3 ≤ colength I

/-- Odd-dimension GSV index gap: for odd `n > 0` and a non-weighted-homogeneous isolated
hypersurface singularity, the restricted colength `colength (I ⊔ (f))` is at least `3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Even n → ∀ (f : Ambient n → ℂ) (hf : AnalyticAt ℂ f 0),
    f 0 = 0 → fderiv ℂ f 0 = 0 →
    let equation := toGerm f hf
    let jacobian := Ideal.span (Set.range (partialGerm f hf))
    IsReduced (LocalRingAtZero n ⧸ Ideal.span {equation}) →
    Module.Finite ℂ (LocalRingAtZero n ⧸ jacobian) →
    equation ∉ jacobian →
    ∀ (v : Fin (n + 1) → Ambient n → ℂ) (hv : ∀ i, AnalyticAt ℂ (v i) 0),
      (∀ i, v i 0 = 0) →
      ∀ k : LocalRingAtZero n,
        let component := fun i => toGerm (v i) (hv i)
        let I := Ideal.span (Set.range component)
        Module.Finite ℂ (LocalRingAtZero n ⧸ I) →
        (∑ i, component i * partialGerm f hf i) = k * equation →
        3 ≤ colength (I ⊔ Ideal.span {equation})

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_09210.main := by
  intro h1 h2 n hn f hf hf0 hfd _ _ hred hfin hnot v hv hv0 k _ _ hI hrel
  by_cases he : Even n
  · simp only [he, ↓reduceIte]
    exact h1 n hn he f hf hf0 hfd hred hfin hnot v hv hv0 k hI hrel
  · simp only [he, ↓reduceIte]
    exact h2 n hn he f hf hf0 hfd hred hfin hnot v hv hv0 k hI hrel

end OMA.R_arxiv_2605_09210_R1
