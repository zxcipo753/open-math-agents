import FormalConjectures.ErdosProblems.«1101»

/-!
# Reduction for Erdős Problem 1101, Part (i)

We unconditionally discharge exponents `k = 0` and `k = 1`:
* For `k = 0`, `StrictMono u` gives `n ≤ u n`, contradicting `u n = O(1)`.
* For `k = 1`, `u n = O(n)` yields `1 / (C * n) ≤ 1 / u n` eventually, contradicting
  `Summable (fun n => 1 / (u n : ℝ))` via divergence of the harmonic series.

The remaining polynomial exponents `k ≥ 2` are split by parity into even (`H1`) and odd (`H2`).
-/

namespace OMA.R_Erdos1101_erdos_1101_parts_i_R2

open Filter

private lemma not_isGood_O_one {u : ℕ → ℕ} (hmono : StrictMono u)
    (hO : (fun n => (u n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 0)) : False := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨M, hM⟩ := exists_nat_gt (max C 0)
  let n := max N M
  have h1 := hN n (le_max_left N M)
  simp only [pow_zero, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (u n)), abs_one, mul_one] at h1
  have h2 : (n : ℝ) ≤ (u n : ℝ) := by exact_mod_cast hmono.id_le n
  have h3 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N M
  have h4 : C ≤ max C 0 := le_max_left C 0
  linarith

private lemma not_isGood_O_linear {u : ℕ → ℕ} (hmono : StrictMono u)
    (hsum : Summable (fun n : ℕ => 1 / (u n : ℝ)))
    (hO : (fun n => (u n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 1)) : False := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hle : ∀ n ≥ max N 1, (1 / C') * (1 / (n : ℝ)) ≤ 1 / (u n : ℝ) := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have h1 := hN n hnN
    simp only [pow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (u n)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
    have hu_le : (u n : ℝ) ≤ C' * (n : ℝ) := by
      have hCC' : C ≤ C' := le_max_left C 1
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hu_pos : (0 : ℝ) < (u n : ℝ) := by
      have : 1 ≤ u n := le_trans hn1 (hmono.id_le n)
      exact_mod_cast (by omega : 0 < u n)
    have hCn_pos : 0 < C' * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    calc (1 / C') * (1 / (n : ℝ)) = 1 / (C' * (n : ℝ)) := by ring
      _ ≤ 1 / (u n : ℝ) := one_div_le_one_div_of_le hu_pos hu_le
  have hsum_shift : Summable (fun n : ℕ => 1 / (u (n + max N 1) : ℝ)) :=
    hsum.comp_injective (add_left_injective (max N 1))
  have hsum_harm_shift : Summable (fun n : ℕ => (1 / C') * (1 / ((n + max N 1 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum_shift
    exact hle (n + max N 1) (Nat.le_add_left _ _)
  have hsum_harm_shift' : Summable (fun n : ℕ => 1 / ((n + max N 1 : ℕ) : ℝ)) := by
    have := hsum_harm_shift.mul_left C'
    refine this.congr fun n => ?_
    field_simp [hC'_pos.ne']
  have hsum_harm : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (summable_nat_add_iff (max N 1)).mp hsum_harm_shift'
  exact Real.not_summable_one_div_natCast hsum_harm

def H1 : Prop :=
  ¬ ∃ u, Erdos1101.IsGood u ∧ ∃ k : ℕ, 2 ≤ k ∧ Even k ∧
    (fun n => (u n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ k)

def H2 : Prop :=
  ¬ ∃ u, Erdos1101.IsGood u ∧ ∃ k : ℕ, 2 ≤ k ∧ Odd k ∧
    (fun n => (u n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ k)

theorem main : H1 → H2 → type_of% @Erdos1101.erdos_1101.parts.i := by
  intro h1 h2 ⟨u, hu, k, hk⟩
  rcases k with _ | _ | k'
  · exact not_isGood_O_one hu.1 hk
  · exact not_isGood_O_linear hu.1 hu.2.2.1 hk
  · rcases Nat.even_or_odd (k' + 2) with hev | hodd
    · exact h1 ⟨u, hu, k' + 2, by omega, hev, hk⟩
    · exact h2 ⟨u, hu, k' + 2, by omega, hodd, hk⟩

end OMA.R_Erdos1101_erdos_1101_parts_i_R2
