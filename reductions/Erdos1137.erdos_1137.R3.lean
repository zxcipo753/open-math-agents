import FormalConjectures.ErdosProblems.«1137»

/-!
# Reduction for Erdős Problem 1137

We unconditionally prove that the normalized consecutive-prime-gap ratio
`R x = (max_{n < x} d_n * d_{n-1}) / (max_{n < x} d_n)^2` always lies in `[0, 1]`,
by showing `d_n * d_{n-1} ≤ (max_{m < x} d_m)^2` for every `n < x`.
Using nonnegativity, we reduce `Tendsto R atTop (𝓝 0)` to upper bounds along even (`H1`)
and odd (`H2`) truncation thresholds `x`.
-/

namespace OMA.R_Erdos1137_erdos_1137_R3

open Filter Finset
open scoped Topology

private noncomputable def ratio (x : ℕ) : ℝ :=
  (((range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) /
  (((range x).sup primeGap : ℕ) : ℝ) ^ 2

private lemma ratio_nonneg (x : ℕ) : 0 ≤ ratio x := by
  unfold ratio
  positivity

private lemma ratio_le_one (x : ℕ) : ratio x ≤ 1 := by
  unfold ratio
  set M : ℕ := (range x).sup primeGap
  have hnum : (range x).sup (fun n ↦ primeGap n * primeGap (n - 1)) ≤ M ^ 2 := by
    apply Finset.sup_le
    intro n hn
    have hn_lt : n < x := Finset.mem_range.mp hn
    have h1 : primeGap n ≤ M := Finset.le_sup (f := primeGap) hn
    have h2 : primeGap (n - 1) ≤ M :=
      Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (by omega))
    calc primeGap n * primeGap (n - 1) ≤ M * M := Nat.mul_le_mul h1 h2
      _ = M ^ 2 := (sq M).symm
  have hnum_r : (((range x).sup (fun n ↦ primeGap n * primeGap (n - 1)) : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast hnum
  by_cases hM : (M : ℝ) ^ 2 = 0
  · simp [hM]
  · have hM_pos : 0 < (M : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hM)
    exact (div_le_one hM_pos).mpr hnum_r

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Even x →
    (((range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) /
    (((range x).sup primeGap : ℕ) : ℝ) ^ 2 < ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Odd x →
    (((range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) /
    (((range x).sup primeGap : ℕ) : ℝ) ^ 2 < ε

theorem main : H1 → H2 → type_of% @Erdos1137.erdos_1137 := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  refine ⟨max N1 N2, fun x hx => ?_⟩
  have hx1 : N1 ≤ x := le_trans (le_max_left N1 N2) hx
  have hx2 : N2 ≤ x := le_trans (le_max_right N1 N2) hx
  have _ := ratio_le_one x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rcases Nat.even_or_odd x with hev | hodd
  · exact hN1 x hx1 hev
  · exact hN2 x hx2 hodd

end OMA.R_Erdos1137_erdos_1137_R3
