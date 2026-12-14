import OMAStatements.S_arxiv_2103_11433

/-!
# Reduction for arXiv:2103.11433

We split the Gaussian symmetric-convex transform concavity conjecture by dimension `n ≥ 1`:
* `H1`: the 1-dimensional case `n = 1`,
* `H2`: higher dimensions `2 ≤ n`.
-/

namespace OMA.R_arxiv_2103_11433_R1

open Set

def H1 : Prop :=
  ∀ (K L : Set (OMA.S_arxiv_2103_11433.Space 1)) (t : ℝ),
    OMA.S_arxiv_2103_11433.symmetricConvex K → OMA.S_arxiv_2103_11433.symmetricConvex L →
    t ∈ Icc (0 : ℝ) 1 →
    OMA.S_arxiv_2103_11433.gaussianMass K ∈ Ioo (0 : ℝ) 1 →
    OMA.S_arxiv_2103_11433.gaussianMass L ∈ Ioo (0 : ℝ) 1 →
    OMA.S_arxiv_2103_11433.gaussianMass (OMA.S_arxiv_2103_11433.mix t K L) ∈ Ioo (0 : ℝ) 1 →
    t * OMA.S_arxiv_2103_11433.transform 1 (OMA.S_arxiv_2103_11433.gaussianMass K) +
      (1 - t) * OMA.S_arxiv_2103_11433.transform 1 (OMA.S_arxiv_2103_11433.gaussianMass L) ≤
      OMA.S_arxiv_2103_11433.transform 1 (OMA.S_arxiv_2103_11433.gaussianMass (OMA.S_arxiv_2103_11433.mix t K L))

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (K L : Set (OMA.S_arxiv_2103_11433.Space n)) (t : ℝ),
    OMA.S_arxiv_2103_11433.symmetricConvex K → OMA.S_arxiv_2103_11433.symmetricConvex L →
    t ∈ Icc (0 : ℝ) 1 →
    OMA.S_arxiv_2103_11433.gaussianMass K ∈ Ioo (0 : ℝ) 1 →
    OMA.S_arxiv_2103_11433.gaussianMass L ∈ Ioo (0 : ℝ) 1 →
    OMA.S_arxiv_2103_11433.gaussianMass (OMA.S_arxiv_2103_11433.mix t K L) ∈ Ioo (0 : ℝ) 1 →
    t * OMA.S_arxiv_2103_11433.transform n (OMA.S_arxiv_2103_11433.gaussianMass K) +
      (1 - t) * OMA.S_arxiv_2103_11433.transform n (OMA.S_arxiv_2103_11433.gaussianMass L) ≤
      OMA.S_arxiv_2103_11433.transform n (OMA.S_arxiv_2103_11433.gaussianMass (OMA.S_arxiv_2103_11433.mix t K L))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2103_11433.main := by
  intro h1 h2 n hn K L t hK hL ht hmK hmL hmM
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 K L t hK hL ht hmK hmL hmM
  · exact h2 n (by omega) K L t hK hL ht hmK hmL hmM

end OMA.R_arxiv_2103_11433_R1
