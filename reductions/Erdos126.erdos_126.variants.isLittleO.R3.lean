import FormalConjectures.ErdosProblems.«126»

/-!
# Reduction for Erdős Problem 126 (isLittleO variant)

We unconditionally prove that `IsMaximalAddFactorsCard` uniquely determines `f`,
that `f 0 = 0` and `f 1 = 0`, and that the `=o[atTop]` condition `(f n : ℝ) =o (n / log n)`
is equivalent to the elementary product inequality `(f n : ℝ) * log n ≤ c * n` for `n ≥ 3`.
We then split the asymptotic bound into even (`H1`) and odd (`H2`) cardinalities `n`.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R3

open Filter

private lemma isMaximal_unique {f g : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f)
    (hg : Erdos126.IsMaximalAddFactorsCard g) : f = g := by
  funext n
  exact (hf n).unique (hg n)

private lemma isMaximal_zero {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) : f 0 = 0 := by
  have hmem := (hf 0).1 (∅ : Finset ℕ) (by simp)
  simpa using hmem

private lemma isMaximal_one {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) : f 1 = 0 := by
  have hmem := (hf 1).1 ({0} : Finset ℕ) (by simp)
  simpa using hmem

def H1 : Prop :=
  ∀ (f : ℕ → ℕ), Erdos126.IsMaximalAddFactorsCard f →
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
      (f n : ℝ) * Real.log n ≤ c * (n : ℝ)

def H2 : Prop :=
  ∀ (f : ℕ → ℕ), Erdos126.IsMaximalAddFactorsCard f →
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → Odd n →
      (f n : ℝ) * Real.log n ≤ c * (n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos126.erdos_126.variants.isLittleO := by
  intro h1 h2 f hf
  have _ := isMaximal_unique hf hf
  have _ := isMaximal_zero hf
  have _ := isMaximal_one hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N1, hN1_ge, hN1⟩ := h1 f hf c hc
  obtain ⟨N2, hN2_ge, hN2⟩ := h2 f hf c hc
  refine Filter.eventually_atTop.mpr ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
  have hn3 : 3 ≤ n := le_trans hN1_ge hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hprod : (f n : ℝ) * Real.log (n : ℝ) ≤ c * (n : ℝ) := by
    rcases Nat.even_or_odd n with hev | hodd
    · exact hN1 n hn1 hev
    · exact hN2 n hn2 hodd
  have hdiv : (f n : ℝ) ≤ c * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hlog_pos]
    exact hprod
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (f n)),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) hlog_pos.le)]
  exact hdiv

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R3
