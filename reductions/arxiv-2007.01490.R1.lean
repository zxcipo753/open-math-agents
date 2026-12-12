import OMAStatements.S_arxiv_2007_01490
import Mathlib

/-!
# Reduction `arxiv-2007.01490.R1`

For a rationally hyperbolic simply-connected space `X`, the homotopical series has infinitely many
nonzero integer coefficients, so it cannot be summable at any `t ≥ 1`; moreover the series vanishes
identically at `t = 0`. Thus the boundary cases `r ≤ 0` and `1 ≤ r` are eliminated unconditionally,
reducing the Hilali inequality at the radius of convergence `r` to the strict open interval
`0 < r < 1`, split into the fast-growth regime `0 < r ≤ 1 / 2` (`H1`) and the slow-growth regime
`1 / 2 < r < 1` (`H2`).
-/

namespace OMA.R_arxiv_2007_01490_R1

open OMA.S_arxiv_2007_01490

/-- Hilali inequality at the radius of convergence in the fast-growth regime `0 < r ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X),
    IsRationallyHyperbolic x → ∀ r : ℝ,
      0 < r → r ≤ (1 : ℝ) / 2 →
      IsLUB {t : ℝ | 0 ≤ t ∧ Summable (homotopyTerm x t)} r →
      Summable (homotopyTerm x r) →
      (∑' k, homotopyTerm x r k) ≤ homologyPolynomial X r

/-- Hilali inequality at the radius of convergence in the slow-growth regime `1 / 2 < r < 1`. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X),
    IsRationallyHyperbolic x → ∀ r : ℝ,
      (1 : ℝ) / 2 < r → r < 1 →
      IsLUB {t : ℝ | 0 ≤ t ∧ Summable (homotopyTerm x t)} r →
      Summable (homotopyTerm x r) →
      (∑' k, homotopyTerm x r k) ≤ homologyPolynomial X r

lemma homotopyTerm_zero {X : Type} [TopologicalSpace X] (x : X) (k : ℕ) :
    homotopyTerm x 0 k = 0 := by
  unfold homotopyTerm
  simp

lemma not_summable_of_one_le {X : Type} [TopologicalSpace X] (x : X)
    (hHyp : IsRationallyHyperbolic x) {t : ℝ} (ht : 1 ≤ t) :
    ¬ Summable (homotopyTerm x t) := by
  intro hsum
  have hzero : Filter.Tendsto (homotopyTerm x t) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have hev : ∀ᶠ k in Filter.atTop, homotopyTerm x t k < 1 :=
    hzero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have hinf : {k : ℕ | 0 < Module.finrank ℚ (rationalHomotopy x k)}.Infinite := hHyp.2.2.2
  have hex : ∃ k ∈ {k : ℕ | 0 < Module.finrank ℚ (rationalHomotopy x k)}, N ≤ k := by
    by_contra hall
    have hsub : {k : ℕ | 0 < Module.finrank ℚ (rationalHomotopy x k)} ⊆ Set.Iio N := by
      intro k hk
      by_contra hge
      exact hall ⟨k, hk, not_lt.mp hge⟩
    exact hinf ((Set.finite_Iio N).subset hsub)
  rcases hex with ⟨k, hkpos, hkN⟩
  have hlt : homotopyTerm x t k < 1 := hN k hkN
  have hge1 : (1 : ℝ) ≤ homotopyTerm x t k := by
    unfold homotopyTerm
    have hfr : (1 : ℝ) ≤ (Module.finrank ℚ (rationalHomotopy x k) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hkpos
    have hpow : (1 : ℝ) ≤ t ^ (k + 2) := one_le_pow₀ ht
    nlinarith
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_01490.main := by
  intro h1 h2 X _ _ x hHyp r hLUB hsum
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ Summable (homotopyTerm x t)} := by
    refine ⟨le_refl 0, ?_⟩
    have : homotopyTerm x 0 = fun _ => (0 : ℝ) := funext (homotopyTerm_zero x)
    rw [this]
    exact summable_zero
  have hr_nonneg : 0 ≤ r := hLUB.1 h0_mem
  have hr_lt_one : r < 1 := by
    by_contra hge
    exact not_summable_of_one_le x hHyp (not_lt.mp hge) hsum
  rcases eq_or_lt_of_le hr_nonneg with rfl | hr_pos
  · have hlhs : (∑' k, homotopyTerm x 0 k) = 0 := by
      simp [homotopyTerm_zero]
    have hrhs : homologyPolynomial X 0 = 1 := by
      unfold homologyPolynomial
      simp
    linarith
  · by_cases hhalf : r ≤ (1 : ℝ) / 2
    · exact h1 X x hHyp r hr_pos hhalf hLUB hsum
    · exact h2 X x hHyp r (lt_of_not_ge hhalf) hr_lt_one hLUB hsum

end OMA.R_arxiv_2007_01490_R1
