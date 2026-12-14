import FormalConjectures.ErdosProblems.«462»

/-!
# Reduction for Erdős Problem 462

We unconditionally prove monotonicity of the short-interval least-prime-factor sum in the
window constant `C` (via nonnegativity of `(n.minFac : ℝ) / n`), and split the asymptotic
lower bound by the parity of `x`:
* `H1`: even `x`,
* `H2`: odd `x`.
-/

namespace OMA.R_Erdos462_erdos_462_R3

open Filter

private lemma sum_mono_C {C1 C2 : ℝ} (hC : C1 ≤ C2) (x : ℕ) :
    ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + C1 * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n ≤
    ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + C2 * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.Icc_subset_Icc_right
    apply Nat.floor_mono
    have hnonneg : 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by positivity
    nlinarith
  · intro n _ _
    positivity

def H1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop, Even x →
    c ≤ ∑ n ∈ Finset.Icc x
      ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n

def H2 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop, Odd x →
    c ≤ ∑ n ∈ Finset.Icc x
      ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n

theorem main : H1 → H2 → type_of% @Erdos462.erdos_462 := by
  rintro ⟨C1, c1, hC1, hc1, h1⟩ ⟨C2, c2, hC2, hc2, h2⟩
  refine ⟨max C1 C2, min c1 c2, lt_of_lt_of_le hC1 (le_max_left C1 C2), lt_min hc1 hc2, ?_⟩
  filter_upwards [h1, h2] with x hx1 hx2
  rcases Nat.even_or_odd x with hev | hodd
  · calc min c1 c2 ≤ c1 := min_le_left c1 c2
      _ ≤ ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + C1 * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n := hx1 hev
      _ ≤ ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + max C1 C2 * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n :=
          sum_mono_C (le_max_left C1 C2) x
  · calc min c1 c2 ≤ c2 := min_le_right c1 c2
      _ ≤ ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + C2 * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n := hx2 hodd
      _ ≤ ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + max C1 C2 * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n :=
          sum_mono_C (le_max_right C1 C2) x

end OMA.R_Erdos462_erdos_462_R3
