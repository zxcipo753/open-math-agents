import OMAStatements.S_arxiv_2105_04426
import Mathlib

/-!
# Reduction `arxiv-2105.04426.R1`

Reduces the `EReal`-valued `Filter.liminf` condition `IsZModPowHyperbolic X x p r` to an explicit
eventual exponential lower bound `Real.exp (c * n) ≤ summandCount X x p r n`, and separates the
even prime `p = 2` (`H1`) from odd primes `Odd p` (`H2`).
-/

namespace OMA.R_arxiv_2105_04426_R1

open OMA.S_arxiv_2105_04426 Topology Filter

/-- Explicit exponential growth of `ℤ / 2^r`-summands (`p = 2`). -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [RelCWComplex.Finite (Set.univ : Set X)] [SimplyConnectedSpace X] (x : X),
    IsRationallyHyperbolic X x → ∀ r : ℕ, 0 < r →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Real.exp (c * (n : ℝ)) ≤ (summandCount X x 2 r n : ℝ)

/-- Explicit exponential growth of `ℤ / p^r`-summands for odd primes `p`. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [RelCWComplex.Finite (Set.univ : Set X)] [SimplyConnectedSpace X] (x : X),
    IsRationallyHyperbolic X x → ∀ p : ℕ, p.Prime → Odd p → ∀ r : ℕ, 0 < r →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Real.exp (c * (n : ℝ)) ≤ (summandCount X x p r n : ℝ)

lemma isZModPowHyperbolic_of_exp_bound {X : Type} [TopologicalSpace X] (x : X) (p r : ℕ)
    {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n → Real.exp (c * (n : ℝ)) ≤ (summandCount X x p r n : ℝ)) :
    IsZModPowHyperbolic X x p r := by
  unfold IsZModPowHyperbolic
  let g : ℕ → EReal := fun n => ((Real.log (summandCount X x p r n) / n : ℝ) : EReal)
  have hle : ((c : ℝ) : EReal) ≤ Filter.liminf g atTop := by
    apply Filter.le_liminf_of_le (u := g)
    rw [Filter.eventually_atTop]
    refine ⟨max N 1, ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hexp := hN n hnN
    have hlog : c * (n : ℝ) ≤ Real.log (summandCount X x p r n : ℝ) := by
      calc
        c * (n : ℝ) = Real.log (Real.exp (c * (n : ℝ))) := (Real.log_exp _).symm
        _ ≤ Real.log (summandCount X x p r n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
    have hdiv : c ≤ Real.log (summandCount X x p r n : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr hlog
    exact EReal.coe_le_coe_iff.mpr hdiv
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc) hle

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2105_04426.main := by
  intro h1 h2 X _ _ _ _ _ x hHyp p hp r hr
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rcases h1 X x hHyp r hr with ⟨c, hc, N, hN⟩
    exact isZModPowHyperbolic_of_exp_bound x 2 r hc hN
  · rcases h2 X x hHyp p hp hodd r hr with ⟨c, hc, N, hN⟩
    exact isZModPowHyperbolic_of_exp_bound x p r hc hN

end OMA.R_arxiv_2105_04426_R1
