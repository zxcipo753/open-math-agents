import OMAStatements.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes

/-!
# Selberg Divisor-Sieve Reduction of the Infinitude of Sophie Germain Primes

Reduces the infinitude of Sophie Germain primes (`{p : ℕ | p.Prime ∧ (2 * p + 1).Prime}.Infinite`)
to the Maynard–GPY–Selberg divisor-sieve criterion on the admissible linear pair `(n, 2n + 1)`
restricted to the unique admissible congruence class `n ≡ 5 (mod 6)`:
- `H1`: positivity of the Hardy–Littlewood / Sophie Germain singular series `S_SG` together with
  the Selberg second-moment asymptotic for the divisor-sieve weights `w(N, n)` attached to
  `n * (2 * n + 1)` on `(N, 2N]` (unconditionally true by the 2D Selberg sieve).
- `H2`: existence of a sieve level `r ∈ (0, 1/4)`, degree `l ≥ 1`, and excess `δ > 0` such that
  infinitely often the weighted prime-logarithm sum over `n ∈ (N, 2N]` with `n ≡ 5 (mod 6)`
  exceeds `(S_SG + δ) * C(N) * log(4N + 1)`.

In `main`, `H1` bounds the filtered total weight on `{n ∈ (N, 2N] | n % 6 = 5}` strictly below
`(S_SG + δ) * C(N)` for all large `N`; comparing with `H2` and applying finite-sum pigeonhole
produces arbitrarily large `n` with `log(4N + 1) < 1_{n prime} log n + 1_{2n+1 prime} log(2n+1)`,
forcing both `n` and `2n + 1` to be prime.
-/

namespace OMA.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R2

open Filter Finset Real OMA.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes
open scoped Topology BigOperators ArithmeticFunction.Moebius

/-- Positivity of the Sophie Germain singular series `S_SG` and the Selberg divisor-sieve
second-moment asymptotic on `(N, 2N]` for the admissible product `n * (2 * n + 1)`. -/
def H1 : Prop :=
  let S_SG : ℝ := ∏' p : Nat.Primes,
    (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  0 < S_SG ∧
  ∀ r : ℝ, 0 < r → r < 1 / 4 → ∀ l : ℕ, 1 ≤ l →
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ n * (2 * n + 1)),
          (μ d : ℝ) * (Real.log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (Real.log (R N)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc N (2 * N), w N n) / (S_SG * C N)) atTop (𝓝 1)

/-- Weighted prime-logarithm sieve excess over `n ∈ (N, 2N]` in the admissible residue class
`n ≡ 5 (mod 6)` for the Sophie Germain pair `(n, 2 * n + 1)`. -/
def H2 : Prop :=
  let S_SG : ℝ := ∏' p : Nat.Primes,
    (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l : ℕ, 1 ≤ l ∧ ∃ δ : ℝ, 0 < δ ∧
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ n * (2 * n + 1)),
          (μ d : ℝ) * (Real.log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (Real.log (R N)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    ∃ᶠ N : ℕ in atTop,
      (S_SG + δ) * C N * Real.log (4 * (N : ℝ) + 1) ≤
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 6 = 5),
          ((if n.Prime then Real.log (n : ℝ) else 0) +
           (if (2 * n + 1).Prime then Real.log (2 * (n : ℝ) + 1) else 0)) * w N n

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes.main := by
  intro h1 h2
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  set S_SG : ℝ := ∏' p : Nat.Primes,
    (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  rcases h1 with ⟨hS_pos, hMom⟩
  rcases h2 with ⟨r, hr0, hr4, l, hl1, δ, hδ, hFreq⟩
  set R : ℕ → ℝ := fun N => (N : ℝ) ^ r
  set w : ℕ → ℕ → ℝ := fun N n =>
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ n * (2 * n + 1)),
        (μ d : ℝ) * (Real.log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  set C : ℕ → ℝ := fun N => (N : ℝ) * (Real.log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  have hTend : Tendsto (fun N : ℕ => (∑ n ∈ Ioc N (2 * N), w N n) / (S_SG * C N)) atTop (𝓝 1) :=
    hMom r hr0 hr4 l hl1
  have h1lt : (1 : ℝ) < (S_SG + δ) / S_SG := by
    rw [one_lt_div hS_pos]
    linarith
  have hEvRatio : ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc N (2 * N), w N n) / (S_SG * C N) < (S_SG + δ) / S_SG :=
    hTend.eventually (gt_mem_nhds h1lt)
  have hCpos : ∀ N : ℕ, 2 ≤ N → 0 < C N := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hRgt1 : (1 : ℝ) < R N := Real.one_lt_rpow hNgt1 hr0
    have hlogR : 0 < Real.log (R N) := Real.log_pos hRgt1
    have hch : (0 : ℝ) < (Nat.choose (2 * l) l : ℝ) := by
      exact_mod_cast Nat.choose_pos (show l ≤ 2 * l by omega)
    have hfac : (0 : ℝ) < (Nat.factorial (2 + 2 * l) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 + 2 * l)
    exact div_pos (mul_pos (mul_pos hNpos (pow_pos hlogR _)) hch) hfac
  have hEvSum : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ ∑ n ∈ Ioc N (2 * N), w N n < (S_SG + δ) * C N := by
    filter_upwards [eventually_ge_atTop 2, hEvRatio] with N hN hrat
    refine ⟨hN, ?_⟩
    have hSC : 0 < S_SG * C N := mul_pos hS_pos (hCpos N hN)
    have hmul : ∑ n ∈ Ioc N (2 * N), w N n < ((S_SG + δ) / S_SG) * (S_SG * C N) :=
      (div_lt_iff₀ hSC).mp hrat
    have hsimp : ((S_SG + δ) / S_SG) * (S_SG * C N) = (S_SG + δ) * C N := by
      field_simp [hS_pos.ne']
    rwa [hsimp] at hmul
  refine Set.infinite_of_forall_exists_gt ?_
  intro M
  have hEvAll : ∀ᶠ N : ℕ in atTop,
      M ≤ N ∧ 2 ≤ N ∧ ∑ n ∈ Ioc N (2 * N), w N n < (S_SG + δ) * C N := by
    filter_upwards [eventually_ge_atTop M, hEvSum] with N hMN ⟨hN2, hlt⟩
    exact ⟨hMN, hN2, hlt⟩
  have hEx : ∃ N : ℕ, (M ≤ N ∧ 2 ≤ N ∧ ∑ n ∈ Ioc N (2 * N), w N n < (S_SG + δ) * C N) ∧
      (S_SG + δ) * C N * Real.log (4 * (N : ℝ) + 1) ≤
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 6 = 5),
          ((if n.Prime then Real.log (n : ℝ) else 0) +
           (if (2 * n + 1).Prime then Real.log (2 * (n : ℝ) + 1) else 0)) * w N n :=
    (hFreq.and_eventually hEvAll).exists.imp fun N ⟨h1N, h2N⟩ => ⟨h2N, h1N⟩
  obtain ⟨N, ⟨hMN, hN2, hSumLt⟩, hPrimeGe⟩ := hEx
  have hwnn : ∀ n : ℕ, 0 ≤ w N n := fun n => sq_nonneg _
  have hFiltLe : ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 6 = 5), w N n ≤
      ∑ n ∈ Ioc N (2 * N), w N n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hwnn n)
  have hLogPos : 0 < Real.log (4 * (N : ℝ) + 1) := by
    apply Real.log_pos
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hStrict :
      ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 6 = 5), Real.log (4 * (N : ℝ) + 1) * w N n <
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 6 = 5),
          ((if n.Prime then Real.log (n : ℝ) else 0) +
           (if (2 * n + 1).Prime then Real.log (2 * (n : ℝ) + 1) else 0)) * w N n := by
    rw [← Finset.mul_sum]
    calc
      Real.log (4 * (N : ℝ) + 1) * ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 6 = 5), w N n
          ≤ Real.log (4 * (N : ℝ) + 1) * ∑ n ∈ Ioc N (2 * N), w N n :=
        mul_le_mul_of_nonneg_left hFiltLe hLogPos.le
      _ < Real.log (4 * (N : ℝ) + 1) * ((S_SG + δ) * C N) :=
        mul_lt_mul_of_pos_left hSumLt hLogPos
      _ = (S_SG + δ) * C N * Real.log (4 * (N : ℝ) + 1) := mul_comm _ _
      _ ≤ _ := hPrimeGe
  obtain ⟨n, hnMem, hnLt⟩ := Finset.exists_lt_of_sum_lt hStrict
  have hnIoc := (Finset.mem_filter.mp hnMem).1
  have hnGtN : N < n := (Finset.mem_Ioc.mp hnIoc).1
  have hnLe2N : n ≤ 2 * N := (Finset.mem_Ioc.mp hnIoc).2
  have hwPos : 0 < w N n := by
    by_contra hle
    have hw0 : w N n = 0 := le_antisymm (not_lt.mp hle) (hwnn n)
    rw [hw0, mul_zero, mul_zero] at hnLt
    exact lt_irrefl 0 hnLt
  have hLogLt : Real.log (4 * (N : ℝ) + 1) <
      (if n.Prime then Real.log (n : ℝ) else 0) +
      (if (2 * n + 1).Prime then Real.log (2 * (n : ℝ) + 1) else 0) :=
    lt_of_mul_lt_mul_right hnLt hwPos.le
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2nPosR : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hnLe4N : (n : ℝ) ≤ 4 * (N : ℝ) + 1 := by
    have : n ≤ 4 * N + 1 := by omega
    exact_mod_cast this
  have h2nLe4N : 2 * (n : ℝ) + 1 ≤ 4 * (N : ℝ) + 1 := by
    have : 2 * n + 1 ≤ 4 * N + 1 := by omega
    exact_mod_cast this
  have hlognLe : Real.log (n : ℝ) ≤ Real.log (4 * (N : ℝ) + 1) :=
    Real.log_le_log hnPosR hnLe4N
  have hlog2nLe : Real.log (2 * (n : ℝ) + 1) ≤ Real.log (4 * (N : ℝ) + 1) :=
    Real.log_le_log h2nPosR h2nLe4N
  have hp1 : n.Prime := by
    by_contra hnp
    rw [if_neg hnp, zero_add] at hLogLt
    by_cases h2p : (2 * n + 1).Prime
    · rw [if_pos h2p] at hLogLt
      linarith
    · rw [if_neg h2p] at hLogLt
      linarith
  have hp2 : (2 * n + 1).Prime := by
    by_contra h2np
    rw [if_pos hp1, if_neg h2np, add_zero] at hLogLt
    linarith
  exact ⟨n, ⟨hp1, hp2⟩, by omega⟩

end OMA.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R2
