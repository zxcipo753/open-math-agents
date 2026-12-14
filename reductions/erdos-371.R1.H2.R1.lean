import OMAReductions.R_erdos_371_R1

/-!
# Symmetric Diagonal (`a = b`) vs. Asymmetric Off-Diagonal (`a ≠ b`) Split for `erdos-371.R1.H2`

Splits the asymptotic independence of consecutive smooth numbers `erdos-371.R1.H2` cleanly by
whether the two smoothness exponents `a, b ∈ (0, 1)` coincide:
- `H1`: symmetric diagonal `a = b` (`0 < a < 1`);
- `H2`: asymmetric off-diagonal pairs `a ≠ b` (`0 < a < 1`, `0 < b < 1`).
-/

namespace OMA.R_erdos_371_R1_H2_R1

open Filter Topology

/-- Symmetric diagonal case `a = b` (`0 < a < 1`). -/
def H1 : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 →
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a ∧
          (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a)).card : ℝ) / N -
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a)).card : ℝ) / N) *
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a)).card : ℝ) / N))
      atTop (𝓝 0)

/-- Asymmetric off-diagonal case `a ≠ b` (`0 < a < 1`, `0 < b < 1`). -/
def H2 : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → a ≠ b →
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a ∧
          (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ) / N -
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => ((n.primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ a)).card : ℝ) / N) *
      ((((Finset.Icc 1 N).filter
          (fun n : ℕ => (((n + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ) / N))
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_erdos_371_R1.H2 := by
  intro h1 h2 a b ha0 ha1 hb0 hb1
  by_cases hab : a = b
  · subst hab
    exact h1 a ha0 ha1
  · exact h2 a b ha0 ha1 hb0 hb1 hab

end OMA.R_erdos_371_R1_H2_R1
