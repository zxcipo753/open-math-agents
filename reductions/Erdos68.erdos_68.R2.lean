import FormalConjectures.ErdosProblems.«68»

/-!
# Reduction for Erdős Problem 68

We unconditionally prove that the series `S = ∑' n, 1 / ((n + 2)! - 1)` converges
(via comparison with `1 / 2^n`) and satisfies `1 ≤ S` (hence `0 < S`), reducing
irrationality of `S` strictly to non-equality with positive fractions `p / q` (`q ≥ 1`).
We then split positive denominators `q ≥ 1` by parity into even (`H1`) and odd (`H2`).
-/

namespace OMA.R_Erdos68_erdos_68_R2

private lemma two_pow_le_fact_sub_one (n : ℕ) : 2 ^ n ≤ (n + 2).factorial - 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hfact : (k + 1 + 2).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    have hpos : 1 ≤ (k + 2).factorial := Nat.factorial_pos (k + 2)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hle : 2 * (k + 2).factorial ≤ (k + 3) * (k + 2).factorial :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private lemma summable_series : Summable (fun n : ℕ => 1 / (((n + 2).factorial - 1 : ℕ) : ℝ)) := by
  have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hle : (2 : ℝ) ^ n ≤ (((n + 2).factorial - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_pow_le_fact_sub_one n
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hpos hle

private lemma series_ge_one :
    (1 : ℝ) ≤ ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ) := by
  have hcast : (fun n : ℕ => 1 / ((n + 2).factorial - 1 : ℝ)) =
      (fun n : ℕ => 1 / (((n + 2).factorial - 1 : ℕ) : ℝ)) := by
    funext n
    have hpos : 1 ≤ (n + 2).factorial := Nat.factorial_pos (n + 2)
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hcast]
  have h0 := summable_series.le_tsum 0 (fun n _ => by positivity)
  have hterm : (1 : ℝ) / (((0 + 2).factorial - 1 : ℕ) : ℝ) = 1 := by norm_num
  linarith

def H1 : Prop :=
  ∀ p q : ℕ, 1 ≤ q → Even q →
    (p : ℝ) / (q : ℝ) ≠ ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)

def H2 : Prop :=
  ∀ p q : ℕ, 1 ≤ q → Odd q →
    (p : ℝ) / (q : ℝ) ≠ ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)

theorem main : H1 → H2 → type_of% @Erdos68.erdos_68 := by
  intro h1 h2
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hpos : (0 : ℝ) < (r : ℝ) := by linarith [series_ge_one]
  have hrpos : (0 : ℚ) < r := Rat.cast_pos.mp hpos
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hrpos.le
  let p : ℕ := r.num.toNat
  let q : ℕ := r.den
  have hq : 1 ≤ q := r.den_pos
  have hreq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def]
    have hp_int : (p : ℤ) = r.num := Int.toNat_of_nonneg hnum_nonneg
    have hp : (p : ℝ) = (r.num : ℝ) := by exact_mod_cast hp_int
    rw [hp]
  rw [hreq] at hr
  rcases Nat.even_or_odd q with hev | hodd
  · exact h1 p q hq hev hr
  · exact h2 p q hq hodd hr

end OMA.R_Erdos68_erdos_68_R2
