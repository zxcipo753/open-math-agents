import FormalConjectures.ErdosProblems.«644»

/-!
# Upper-and-Lower One-Sided Asymptotic Split of Erdos Problem 644 (Part i)

Splits the asymptotic equivalence `f(k, 7) ~ (3 / 4) * k` into its upper asymptotic bound
`∀ ε > 0, ∀ᶠ k, f(k, 7) ≤ (3 / 4 + ε) * k` and its lower asymptotic bound
`∀ ε > 0, ∀ᶠ k, (3 / 4 - ε) * k ≤ f(k, 7)`.
-/

namespace OMA.R_Erdos644_erdos_644_parts_i_R3

open Filter Asymptotics

/-- Asymptotic upper bound `(3 / 4 + ε) * k`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) ≤ (3 / 4 + ε) * (k : ℝ)

/-- Asymptotic lower bound `(3 / 4 - ε) * k`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (3 / 4 - ε) * (k : ℝ) ≤ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)

theorem main : H1 → H2 → type_of% @Erdos644.erdos_644.parts.i := by
  intro h1 h2
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun k => ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) / ((3 / 4 : ℝ) * k), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : (0 : ℝ) < (3 / 4 : ℝ) * (ε / 2) := by positivity
    have hev : ∀ᶠ k : ℕ in atTop,
        ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) ≤ (3 / 4 + (3 / 4) * (ε / 2)) * (k : ℝ) ∧
        (3 / 4 - (3 / 4) * (ε / 2)) * (k : ℝ) ≤ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) ∧
        1 ≤ k := by
      filter_upwards [h1 _ hε', h2 _ hε', eventually_ge_atTop 1] with k hk1 hk2 hk3
      exact ⟨hk1, hk2, hk3⟩
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rcases hN k hk with ⟨hup, hlo, hk1⟩
    have hk_pos : (0 : ℝ) < (3 / 4 : ℝ) * (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    rw [Real.dist_eq, abs_lt]
    constructor
    · have hsub : (1 - ε) * ((3 / 4 : ℝ) * k) < ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) := by
        nlinarith
      have hdiv : 1 - ε < ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) / ((3 / 4 : ℝ) * k) :=
        (lt_div_iff₀ hk_pos).mpr hsub
      linarith
    · have hsub : ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) < (1 + ε) * ((3 / 4 : ℝ) * k) := by
        nlinarith
      have hdiv : ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) / ((3 / 4 : ℝ) * k) < 1 + ε :=
        (div_lt_iff₀ hk_pos).mpr hsub
      linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (3 / 4 : ℝ) * (k : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    exact (div_mul_cancel₀ _ hk_ne).symm

end OMA.R_Erdos644_erdos_644_parts_i_R3
