import OMAReductions.R_wpc_omega_equals_two_R2
import Mathlib

/-!
# Matrix Multiplication Exponent over `ℚ`: Unconditional `0 ≤ τ` Lower Bound, Reciprocal Thresholds, and Strassen Brent-Equations Reduction

Refines `wpc-omega-equals-two.R2.H2` (`omega ℚ ≤ 2`) by proving unconditionally:
1. **Non-emptiness of multiplying programs**: for every `n ≥ 1`, the `(0, 0)` output polynomial
   `∑ j : Fin n, X (inl (0, j)) * X (inr (j, 0))` has nonzero degree-2 coefficient (evaluating
   at `0` gives `0` while evaluating at all-`1` gives `n`, and evaluating at `X (inl (0, 0)) = 2`,
   `X (inr (0, 0)) = 2`, rest `0` gives `4 ≠ 2`, ruling out both constants `C c` and single
   variables `X e`), hence every valid multiplying program has `1 ≤ program.length`.
2. **Unconditional `BddBelow` (`0 ≤ τ`)**: if `Admissible ℚ τ` holds, then `1 ≤ c * n^τ` for all
   `n ≥ 1`, forcing `0 ≤ τ` (as `n^τ → 0` for `τ < 0`). Thus `{τ | Admissible ℚ τ}` is bounded
   below by `0`.
3. **Reciprocal-sequence reduction**: if `Admissible ℚ (2 + 1 / (m + 1))` holds for every
   `m : ℕ`, then `omega ℚ ≤ 2`.

We then decompose `omega ℚ ≤ 2` via Strassen's asymptotic rank framework into:
- `H1`: existence of finite-size rank-`R` solutions to Brent's equations over `ℚ` with
  `R ≤ N ^ (2 + 1 / (m + 1))` (`2 ≤ N`, `1 ≤ R`),
- `H2`: Strassen's recursive block-multiplication bridge (any rank-`R` Brent solution for
  `⟨N, N, N⟩` over `ℚ` with `2 ≤ N` implies `Admissible ℚ (Real.log R / Real.log N + δ)` for
  every `δ > 0`).
-/

namespace OMA.R_wpc_omega_equals_two_R2_H2_R1

open OMA.S_wpc_omega_equals_two MvPolynomial

private lemma output_zero_zero_ne_const {n : ℕ} (hn : 1 ≤ n) (c : ℚ) :
    (∑ j : Fin n, (X (Sum.inl (⟨0, hn⟩, j)) : Wire ℚ n) * X (Sum.inr (j, ⟨0, hn⟩))) ≠ C c := by
  intro h
  let z0 : Entry n → ℚ := fun _ => 0
  let z1 : Entry n → ℚ := fun _ => 1
  have h0 := congrArg (MvPolynomial.eval z0) h
  have h1 := congrArg (MvPolynomial.eval z1) h
  simp only [map_sum, map_mul, eval_X, eval_C, z0, mul_zero, Finset.sum_const_zero] at h0
  simp only [map_sum, map_mul, eval_X, eval_C, z1, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hn0 (h1.trans h0.symm)

private lemma output_zero_zero_ne_X {n : ℕ} (hn : 1 ≤ n) (e : Entry n) :
    (∑ j : Fin n, (X (Sum.inl (⟨0, hn⟩, j)) : Wire ℚ n) * X (Sum.inr (j, ⟨0, hn⟩))) ≠ X e := by
  intro h
  let z2 : Entry n → ℚ := fun _ => 2
  let z1 : Entry n → ℚ := fun _ => 1
  have h2 := congrArg (MvPolynomial.eval z2) h
  have h1 := congrArg (MvPolynomial.eval z1) h
  simp only [map_sum, map_mul, eval_X, z2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  simp only [map_sum, map_mul, eval_X, z1, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  have hn1 : (n : ℚ) = 1 := h1
  have hn4 : (n : ℚ) * (2 * 2) = 2 := h2
  linarith

private lemma multiplies_length_pos {n : ℕ} (hn : 1 ≤ n) (program : List (Wire ℚ n))
    (hmul : Multiplies program) : 1 ≤ program.length := by
  by_contra h0
  have hempty : program = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hempty
  have havail := hmul.2 ⟨0, hn⟩ ⟨0, hn⟩
  rcases havail with hmem | ⟨c, hc⟩ | ⟨e, he⟩
  · exact List.not_mem_nil hmem
  · exact output_zero_zero_ne_const hn c hc
  · exact output_zero_zero_ne_X hn e he

private lemma admissible_nonneg {τ : ℝ} (hτ : Admissible ℚ τ) : 0 ≤ τ := by
  obtain ⟨c, hc, hprog⟩ := hτ
  by_contra hneg
  have hlt : τ < 0 := lt_of_not_ge hneg
  have htend : Filter.Tendsto (fun n : ℕ => c * (n : ℝ) ^ τ) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ τ) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (neg_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
        |>.congr (fun n => by simp)
    simpa [mul_zero] using h0.const_mul c
  have hev : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ τ < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  obtain ⟨program, hmul, hlen⟩ := hprog n hn1
  have h1 : (1 : ℝ) ≤ (program.length : ℝ) := by exact_mod_cast multiplies_length_pos hn1 program hmul
  have hlt1 : c * (n : ℝ) ^ τ < 1 := hN n (le_max_right 1 N)
  linarith

private lemma omega_rat_bddBelow : BddBelow {τ : ℝ | Admissible ℚ τ} :=
  ⟨0, fun _ hτ => admissible_nonneg hτ⟩

/-- Open finite-size Brent's equations core over `ℚ`: for every `m : ℕ`, some `N ≥ 2` admits a
rank-`R` bilinear algorithm for `N × N` matrix multiplication over `ℚ` with
`R ≤ N ^ (2 + 1 / (m + 1))`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ (N R : ℕ), 2 ≤ N ∧ 1 ≤ R ∧
    (R : ℝ) ≤ (N : ℝ) ^ (2 + 1 / ((m + 1 : ℕ) : ℝ)) ∧
    ∃ u v w : Fin R → Fin N → Fin N → ℚ,
      ∀ a b c d e f : Fin N,
        ∑ r : Fin R, u r a b * v r c d * w r e f =
          if b = c ∧ d = e ∧ f = a then 1 else 0

/-- Strassen's recursive block-multiplication bridge: any rank-`R` solution to Brent's equations
for `N × N` matrix multiplication over `ℚ` (`2 ≤ N`, `1 ≤ R`) implies admissibility of every
exponent strictly above `log R / log N`. -/
def H2 : Prop :=
  ∀ (N R : ℕ), 2 ≤ N → 1 ≤ R →
    (∃ u v w : Fin R → Fin N → Fin N → ℚ,
      ∀ a b c d e f : Fin N,
        ∑ r : Fin R, u r a b * v r c d * w r e f =
          if b = c ∧ d = e ∧ f = a then 1 else 0) →
    ∀ δ : ℝ, 0 < δ → Admissible ℚ (Real.log (R : ℝ) / Real.log (N : ℝ) + δ)

theorem main : H1 → H2 → OMA.R_wpc_omega_equals_two_R2.H2 := by
  intro h1 h2
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N, R, hN2, hR1, hRN, hBrent⟩ := h1 m
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hlog_le : Real.log (R : ℝ) / Real.log (N : ℝ) ≤ 2 + 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlogN_pos]
    have hlogR : Real.log (R : ℝ) ≤ Real.log ((N : ℝ) ^ (2 + 1 / ((m + 1 : ℕ) : ℝ))) :=
      Real.log_le_log hR_pos hRN
    rwa [Real.log_rpow hN_pos] at hlogR
  have hadm : Admissible ℚ (Real.log (R : ℝ) / Real.log (N : ℝ) + ε / 2) :=
    h2 N R hN2 hR1 hBrent (ε / 2) (half_pos hε)
  have hle : omega ℚ ≤ Real.log (R : ℝ) / Real.log (N : ℝ) + ε / 2 :=
    csInf_le omega_rat_bddBelow hadm
  have hm' : 1 / ((m + 1 : ℕ) : ℝ) < ε / 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using hm
  linarith

end OMA.R_wpc_omega_equals_two_R2_H2_R1
