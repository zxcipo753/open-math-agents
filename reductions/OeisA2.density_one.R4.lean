import FormalConjectures.OEIS.«2»

/-!
# Symbol-Balance and Exhaustiveness Decomposition for Kolakoski Density (`R4`)

Reduces `OeisA2.density_one` (`{n | a n = 1}.HasDensity (1 / 2)`) to two independent frequency
limits on the `{1, 2}`-alphabet:
- `H1`: Asymptotic `1`-vs-`2` balance: `partialDensity {a = 1} - partialDensity {a = 2} → 0`.
- `H2`: Alphabet exhaustiveness: `partialDensity {a = 1} + partialDensity {a = 2} → 1`.

Recombines `H1` and `H2` algebraically via `f₁ = ((f₁ - f₂) + (f₁ + f₂)) / 2 → (0 + 1) / 2 = 1 / 2`.
-/

namespace OMA.R_OeisA2_density_one_R4

open Filter Topology

/-- Asymptotic `1`-vs-`2` balance in the Kolakoski sequence. -/
def H1 : Prop :=
  Tendsto (fun b : ℕ =>
      ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b -
      ({n : ℕ | OeisA2.a n = 2} : Set ℕ).partialDensity Set.univ b)
    atTop (𝓝 0)

/-- Combined partial density of `1`s and `2`s tends to `1`. -/
def H2 : Prop :=
  Tendsto (fun b : ℕ =>
      ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b +
      ({n : ℕ | OeisA2.a n = 2} : Set ℕ).partialDensity Set.univ b)
    atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OeisA2.density_one := by
  intro h1 h2
  rw [Set.HasDensity]
  have hcomb : Tendsto (fun b : ℕ =>
      ((({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b -
        ({n : ℕ | OeisA2.a n = 2} : Set ℕ).partialDensity Set.univ b) +
       (({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b +
        ({n : ℕ | OeisA2.a n = 2} : Set ℕ).partialDensity Set.univ b)) / 2)
      atTop (𝓝 ((0 + 1) / 2)) :=
    (h1.add h2).div_const 2
  have hhalf : ((0 + 1 : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf] at hcomb
  refine hcomb.congr (fun b => ?_)
  ring

end OMA.R_OeisA2_density_one_R4
