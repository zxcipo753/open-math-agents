import OMAStatements.S_wp_sarnak_conjecture

/-!
# Invertible vs. Non-Invertible Zero-Entropy Systems Split for Sarnak's Conjecture

Splits Sarnak's Mobius disjointness conjecture into:
1. `H1`: Invertible zero-entropy topological dynamical systems (`Function.Bijective T`).
2. `H2`: Non-invertible zero-entropy continuous endomorphisms (`¬ Function.Bijective T`).
-/

namespace OMA.R_wp_sarnak_conjecture_R2

open Filter Topology ArithmeticFunction OMA.S_wp_sarnak_conjecture

def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    Function.Bijective T →
    Dynamics.coverEntropy T Set.univ = 0 →
      ∀ (f : X → ℂ), Continuous f → ∀ x : X,
        Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
            ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
          atTop (𝓝 0)

def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    ¬ Function.Bijective T →
    Dynamics.coverEntropy T Set.univ = 0 →
      ∀ (f : X → ℂ), Continuous f → ∀ x : X,
        Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
            ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
          atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_wp_sarnak_conjecture.main := by
  intro h1 h2 X _ _ T hcont hent f hf x
  by_cases hbij : Function.Bijective T
  · exact h1 X T hcont hbij hent f hf x
  · exact h2 X T hcont hbij hent f hf x

end OMA.R_wp_sarnak_conjecture_R2
