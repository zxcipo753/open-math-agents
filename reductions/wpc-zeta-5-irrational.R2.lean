import OMAStatements.S_wpc_zeta_5_irrational
import Mathlib

/-!
# Dirichlet Eta-Zeta Identity and Linear-Form Irrationality Reduction for ζ(5)

We unconditionally establish two analytic ingredients:
1. The exact Dirichlet eta-zeta relation at `s = 5`:
   `∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 = (16 / 15 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5`,
   proved by decomposing the absolutely convergent p-series into even and odd indices.
2. The Dirichlet-Apery linear-form irrationality criterion: if for every `ε > 0` there exist
   integers `p, q` with `0 < |(q : ℝ) * x - p| < ε`, then `Irrational x`.

Using the Mellin-polylogarithm integral representation of `η(5)` (`H1`) together with the
existence of arbitrarily small nonzero integer linear forms in that integral (`H2`), we deduce
`Irrational (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5)`.
-/

open MeasureTheory Set

namespace OMA.R_wpc_zeta_5_irrational_R2

private lemma summable_zeta5 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 5) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 5)⁻¹) :=
    Real.summable_nat_pow_inv.2 (by decide)
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 5)⁻¹) :=
    (summable_nat_add_iff 1).2 h0
  refine h1.congr fun n => ?_
  simp [one_div]

private lemma summable_eta5 :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) := by
  refine Summable.of_norm ?_
  refine summable_zeta5.congr fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp [norm_div, abs_of_pos hpos]

private lemma zeta5_even_add_odd :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) +
      (∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
    ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 := by
  have hz := summable_zeta5
  have hev : Summable (fun k : ℕ => (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) :=
    hz.comp_injective (i := fun k => 2 * k) (fun _ _ h => by dsimp only at h; omega)
  have hod : Summable (fun k : ℕ => (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) :=
    hz.comp_injective (i := fun k => 2 * k + 1) (fun _ _ h => by dsimp only at h; omega)
  exact tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 5) hev hod

private lemma eta5_even_sub_odd :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) +
      -(∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
    ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5 := by
  have he := summable_eta5
  have hev : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) :=
    he.comp_injective (i := fun k => 2 * k) (fun _ _ h => by dsimp only at h; omega)
  have hod : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) :=
    he.comp_injective (i := fun k => 2 * k + 1) (fun _ _ h => by dsimp only at h; omega)
  have hsp := tsum_even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) hev hod
  have h1 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) =
      ∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5 := by
    refine tsum_congr fun k => ?_
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
  have h2 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
      -(∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, neg_div]
  rw [← h1, ← h2]
  exact hsp

private lemma zeta5_odd_eq :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
      (1 / 32 : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 5) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h2 : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [h2, mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num, one_div_mul_one_div]

private lemma zeta5_eq_ratio_mul_eta5 :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) =
      (16 / 15 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) := by
  have hlin : ∀ a b c d : ℝ, a + b = c → a + -b = d → b = (1 / 32 : ℝ) * c → c = (16 / 15 : ℝ) * d :=
    fun _ _ _ _ h1 h2 h3 => by linarith
  exact hlin _ _ _ _ zeta5_even_add_odd eta5_even_sub_odd zeta5_odd_eq

private lemma irrational_of_small_int_linear_forms {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ p q : ℤ, 0 < |(q : ℝ) * x - (p : ℝ)| ∧ |(q : ℝ) * x - (p : ℝ)| < ε) :
    Irrational x := by
  intro ⟨r, hr⟩
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  obtain ⟨p, q, hpos, hlt⟩ := h (1 / (r.den : ℝ)) (by positivity)
  have hval : (q : ℝ) * x - (p : ℝ) = ((q * r.num - p * (r.den : ℤ) : ℤ) : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
    push_cast
    field_simp [hden_pos.ne']
  rw [hval, abs_div, abs_of_pos hden_pos] at hpos hlt
  have hnum_pos : (0 : ℝ) < |((q * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    rwa [div_pos_iff_of_pos_right hden_pos] at hpos
  have hnum_lt : |((q * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| < 1 := by
    have hmul := (div_lt_div_iff_of_pos_right hden_pos).mp hlt
    exact hmul
  have hint_pos : (0 : ℤ) < |q * r.num - p * (r.den : ℤ)| := by
    exact_mod_cast hnum_pos
  have hint_lt : |q * r.num - p * (r.den : ℤ)| < 1 := by
    exact_mod_cast hnum_lt
  omega

/-- Mellin-polylogarithm integral representation of the Dirichlet eta value `η(5)`. -/
def H1 : Prop :=
  (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) =
    (1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)

/-- Existence of arbitrarily small nonzero integer linear forms in the Mellin integral for `η(5)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ,
      0 < |(q : ℝ) * ((1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)) - (p : ℝ)| ∧
      |(q : ℝ) * ((1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)) - (p : ℝ)| < ε

theorem main : H1 → H2 → type_of% @OMA.S_wpc_zeta_5_irrational.main := by
  intro h1 h2
  have hirr_int : Irrational ((1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)) :=
    irrational_of_small_int_linear_forms h2
  have hirr_eta : Irrational (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) := by
    rwa [h1]
  have hirr_zeta : Irrational (((16 / 15 : ℚ) : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5)) :=
    hirr_eta.ratCast_mul (by norm_num)
  rw [zeta5_eq_ratio_mul_eta5]
  simpa using hirr_zeta

end OMA.R_wpc_zeta_5_irrational_R2
