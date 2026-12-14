import OMAStatements.S_erdos_451

/-!
# Explicit Witness Proof of leastGood and Discrete-Parameter Reduction of Erdos Problem 451

Unconditionally proves existence of `leastGood k (sInf {m | good k m})` for every `k ≥ 1`
using the explicit witness `n = (2 * k)! + k + 1`, eliminates the existential `∃ f`, and
reduces the real parameters `ε > 0` and `d > 0` to `1 / m` and integer exponents `m ≥ 1`.
-/

namespace OMA.R_erdos_451_R3

open Filter Finset OMA.S_erdos_451

/-- Subexponential upper bound along reciprocal slopes `1 / m` (`m ≥ 1`). -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ᶠ k : ℕ in atTop,
    ((sInf {n : ℕ | good k n} : ℕ) : ℝ) < Real.exp ((k : ℝ) / (m : ℝ))

/-- Superpolynomial lower bound along positive integer exponents `m ≥ 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ᶠ k : ℕ in atTop,
    (k : ℝ) ^ m < ((sInf {n : ℕ | good k n} : ℕ) : ℝ)

private lemma good_factorial_witness {k : ℕ} (hk : 1 ≤ k) :
    good k (Nat.factorial (2 * k) + k + 1) := by
  refine ⟨?_, ?_⟩
  · have hfac : 2 * k ≤ Nat.factorial (2 * k) := Nat.self_le_factorial (2 * k)
    omega
  · intro p hp hkp hp2k hdvd
    rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
    rcases hdvd with ⟨i, hi, hpi⟩
    rw [mem_Icc] at hi
    have hsub : Nat.factorial (2 * k) + k + 1 - i = Nat.factorial (2 * k) + (k + 1 - i) := by
      omega
    rw [hsub] at hpi
    have hpfac : p ∣ Nat.factorial (2 * k) := hp.dvd_factorial.mpr (by omega)
    have hprem : p ∣ k + 1 - i := (Nat.dvd_add_right hpfac).mp hpi
    have hle : p ≤ k + 1 - i := Nat.le_of_dvd (by omega) hprem
    omega

private lemma leastGood_sInf {k : ℕ} (hk : 1 ≤ k) :
    leastGood k (sInf {n : ℕ | good k n}) := by
  have hne : {m : ℕ | good k m}.Nonempty := ⟨_, good_factorial_witness hk⟩
  exact ⟨Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩

theorem main : H1 → H2 → type_of% @OMA.S_erdos_451.main := by
  intro h1 h2
  refine ⟨fun k => sInf {n : ℕ | good k n}, fun k hk => leastGood_sInf hk, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    filter_upwards [h1 (m + 1) hm1] with k hk
    have hslope : (k : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ε * (k : ℝ) := by
      have h1div : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ε := by
        simpa [Nat.cast_add, Nat.cast_one] using hm.le
      calc (k : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 / ((m + 1 : ℕ) : ℝ)) * (k : ℝ) := by ring
        _ ≤ ε * (k : ℝ) := mul_le_mul_of_nonneg_right h1div (Nat.cast_nonneg k)
    exact lt_of_lt_of_le hk (Real.exp_le_exp.mpr hslope)
  · intro d hd
    let m : ℕ := max 1 ⌈d⌉₊
    have hm1 : 1 ≤ m := le_max_left 1 ⌈d⌉₊
    have hdm : d ≤ (m : ℝ) := le_trans (Nat.le_ceil d) (by exact_mod_cast le_max_right 1 ⌈d⌉₊)
    filter_upwards [h2 m hm1, eventually_ge_atTop 1] with k hk hk1
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hpow : (k : ℝ) ^ d ≤ (k : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge hdm
    exact lt_of_le_of_lt hpow hk

end OMA.R_erdos_451_R3
