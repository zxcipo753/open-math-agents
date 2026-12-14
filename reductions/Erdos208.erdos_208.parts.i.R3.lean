import FormalConjectures.ErdosProblems.«208»

/-!
# Reduction for Erdős Problem 208, Part (i)

We unconditionally discharge all exponents `ε ≥ 1` using Bertrand's postulate:
since every prime is squarefree and `s n ≥ 1`, there exists a prime `p` with
`s n < p ≤ 2 * s n`, forcing `s (n + 1) ≤ 2 * s n` and hence `s (n + 1) - s n ≤ s n ≤ (s n)^ε`.
For the open regime `0 < ε < 1`, we split into even (`H1`) and odd (`H2`) indices `n`.
-/

namespace OMA.R_Erdos208_erdos_208_parts_i_R3

open Filter Erdos208.erdos208

private lemma infinite_squarefree : {n : ℕ | Squarefree n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, hp.squarefree, by omega⟩

private lemma s_pos (n : ℕ) : 1 ≤ s n := by
  have hsq : Squarefree (s n) := Nat.nth_mem_of_infinite infinite_squarefree n
  by_contra hlt
  have h0 : s n = 0 := by omega
  rw [h0] at hsq
  exact not_squarefree_zero hsq

private lemma s_succ_le_two_mul (n : ℕ) : s (n + 1) ≤ 2 * s n := by
  have hpos : s n ≠ 0 := by have := s_pos n; omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (s n) hpos
  have hmono : StrictMono s := Nat.nth_strictMono infinite_squarefree
  have hlt_count : n < Nat.count Squarefree p := by
    have hcount_sn : Nat.count Squarefree (s n) = n :=
      Nat.count_nth_of_infinite infinite_squarefree n
    rw [← hcount_sn]
    exact Nat.count_strict_mono (Nat.nth_mem_of_infinite infinite_squarefree n) hgt
  have hsn1_le : s (n + 1) ≤ p := by
    have hcount_p : Nat.nth Squarefree (Nat.count Squarefree p) = p :=
      Nat.nth_count hp.squarefree
    rw [← hcount_p]
    exact hmono.monotone hlt_count
  exact le_trans hsn1_le hle

private lemma case_eps_ge_one {ε : ℝ} (hε : 1 ≤ ε) :
    (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ) ^ ε) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
  have hmono : StrictMono s := Nat.nth_strictMono infinite_squarefree
  have hlt : s n < s (n + 1) := hmono (Nat.lt_succ_self n)
  have hdiff_nonneg : (0 : ℝ) ≤ (s (n + 1) : ℝ) - (s n : ℝ) := by
    have : (s n : ℝ) ≤ (s (n + 1) : ℝ) := by exact_mod_cast hlt.le
    linarith
  have hgap : (s (n + 1) : ℝ) - (s n : ℝ) ≤ (s n : ℝ) := by
    have h2 : (s (n + 1) : ℝ) ≤ 2 * (s n : ℝ) := by exact_mod_cast s_succ_le_two_mul n
    linarith
  have hge1 : (1 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast s_pos n
  have hrpow : (s n : ℝ) ≤ (s n : ℝ) ^ ε := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hε
  rw [one_mul, Real.norm_of_nonneg hdiff_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact le_trans hgap hrpow

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Even n → (s (n + 1) - s n : ℝ) ≤ C * (s n : ℝ) ^ ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Odd n → (s (n + 1) - s n : ℝ) ≤ C * (s n : ℝ) ^ ε

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.parts.i := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · exact case_eps_ge_one hε1
  · have hlt : ε < 1 := lt_of_not_ge hε1
    obtain ⟨C1, hC1⟩ := h1 ε hε hlt
    obtain ⟨C2, hC2⟩ := h2 ε hε hlt
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C1 C2, ?_⟩
    filter_upwards [hC1, hC2] with n hn1 hn2
    have hmono : StrictMono s := Nat.nth_strictMono infinite_squarefree
    have hdiff_nonneg : (0 : ℝ) ≤ (s (n + 1) : ℝ) - (s n : ℝ) := by
      have : (s n : ℝ) ≤ (s (n + 1) : ℝ) := by exact_mod_cast (hmono (Nat.lt_succ_self n)).le
      linarith
    have hrpow_nonneg : 0 ≤ (s n : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hdiff_nonneg, Real.norm_of_nonneg hrpow_nonneg]
    rcases Nat.even_or_odd n with hev | hodd
    · exact le_trans (hn1 hev) (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hrpow_nonneg)
    · exact le_trans (hn2 hodd) (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hrpow_nonneg)

end OMA.R_Erdos208_erdos_208_parts_i_R3
