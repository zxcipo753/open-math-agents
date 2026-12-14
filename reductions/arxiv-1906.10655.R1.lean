import OMAStatements.S_arxiv_1906_10655

namespace OMA.R_arxiv_1906_10655_R1

open MeasureTheory OMA.S_arxiv_1906_10655
open scoped Classical ENNReal

/-- Below the proposed depth, a finite collection of paired instances
has disjoint solution regions within each pair. Every deterministic
query strategy separates fewer than a third of the pairs by its history. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ k d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ ε : ℝ, 1 / (d : ℝ) ≤ ε → ε ≤ 1 / Real.sqrt d →
    ∀ Q N : ℕ, Q ≤ d ^ c →
    C * Real.log d ^ k * N < (d : ℝ) ^ ((1 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3) →
    ∃ (m : ℕ) (f : Fin m → Bool → E d → ℝ) (g : Fin m → Bool → E d → E d),
      (∀ i b, Admissible (f i b) ∧ IsSubgradientOracle (f i b) (g i b)) ∧
      (∀ i x, IsApproxMin (f i false) ε x → ¬ IsApproxMin (f i true) ε x) ∧
      ∀ B : ParallelAlgorithm d Q,
        3 * (Finset.univ.filter fun i =>
          B.history (g i false) N ≠ B.history (g i true) N).card < m

/-- Paired events of probability at least two thirds have a common
sample in at least one third of the pairwise intersections.
Only the individual events need to be measurable. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (m : ℕ) (S : Fin m → Bool → Set Ω),
      (∀ i b, MeasurableSet (S i b) ∧ (2 / 3 : ℝ≥0∞) ≤ μ (S i b)) →
      ∃ ω : Ω, m ≤ 3 * (Finset.univ.filter fun i =>
        ω ∈ S i false ∧ ω ∈ S i true).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_10655.main := by
  intro hard average c
  obtain ⟨C, hc, k, d₀, family⟩ := hard c
  refine ⟨C, hc, k, d₀, ?_⟩
  intro d hd ε lo hi Q N hq Ω _ μ hμ A solves
  by_contra! short
  obtain ⟨m, f, g, valid, separate, indist⟩ := family d hd ε lo hi Q N hq short
  let S (i : Fin m) (b : Bool) := {ω | IsApproxMin (f i b) ε ((A ω).run (g i b) N)}
  obtain ⟨ω, many⟩ := average Ω μ hμ m S fun i b =>
    solves _ _ (valid i b).1 (valid i b).2
  refine (indist (A ω)).not_ge (many.trans (Nat.mul_le_mul_left 3
    (Finset.card_le_card ?_)))
  intro i hi'
  obtain ⟨hu, hf, ht⟩ := Finset.mem_filter.mp hi'
  refine Finset.mem_filter.mpr ⟨hu, ?_⟩
  intro eq
  have same : (A ω).run (g i false) N = (A ω).run (g i true) N :=
    congrArg (A ω).output eq
  exact separate i _ hf (same.symm ▸ (show IsApproxMin (f i true) ε
    ((A ω).run (g i true) N) from ht))

end OMA.R_arxiv_1906_10655_R1
