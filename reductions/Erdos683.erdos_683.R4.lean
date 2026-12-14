import FormalConjectures.ErdosProblems.«683»

/-!
# Reduction for Erdős Problem 683

We unconditionally discharge the base case `k = 1` (for all `n ≥ 2`, `n.choose 1 = n` has a
prime divisor `p ≥ 2`, so `P n 1 ≥ 2 ≥ 1 = 1^(1+c) ≥ min (n) (1^(1+c))`).
For the remaining regime `2 ≤ k ≤ n / 2`, we split along the quadratic transition `n = k^2`:
* `H1`: large-`n` regime `k ^ 2 ≤ n`,
* `H2`: central regime `n < k ^ 2`.
-/

namespace OMA.R_Erdos683_erdos_683_R4

private lemma case_k_eq_one {c : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (Erdos683.P n 1 : ℝ) ≥ min (↑(n - 1 + 1) : ℝ) ((1 : ℝ) ^ (1 + c)) := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem : p ∈ (n.choose 1).primeFactors := by
    rw [Nat.choose_one_right, Nat.mem_primeFactors]
    exact ⟨hp, hpdvd, by omega⟩
  have hp_le : p ≤ Erdos683.P n 1 := by
    unfold Erdos683.P
    exact Finset.le_sup (f := id) hmem
  have hP_ge : (2 : ℝ) ≤ (Erdos683.P n 1 : ℝ) := by
    have : 2 ≤ Erdos683.P n 1 := le_trans hp.two_le hp_le
    exact_mod_cast this
  have hpow : (1 : ℝ) ^ (1 + c) = 1 := Real.one_rpow _
  rw [hpow]
  have hmin : min (↑(n - 1 + 1) : ℝ) (1 : ℝ) ≤ 1 := min_le_right _ _
  linarith

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ n k : ℕ, 2 ≤ k → k ^ 2 ≤ n →
    (Erdos683.P n k : ℝ) ≥ min (↑(n - k + 1) : ℝ) ((k : ℝ) ^ (1 + c))

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ n k : ℕ, 2 ≤ k → k ≤ n / 2 → n < k ^ 2 →
    (Erdos683.P n k : ℝ) ≥ min (↑(n - k + 1) : ℝ) ((k : ℝ) ^ (1 + c))

theorem main : H1 → H2 → type_of% @Erdos683.erdos_683 := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min c1 c2, lt_min hc1 hc2, fun n k ⟨hk0, hkn⟩ => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    simpa using case_k_eq_one (c := min c1 c2) (n := n) (by omega)
  · have hk2 : 2 ≤ k := by omega
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    by_cases hsq : k ^ 2 ≤ n
    · have hbase := h1 n k hk2 hsq
      have hmono : (k : ℝ) ^ (1 + min c1 c2) ≤ (k : ℝ) ^ (1 + c1) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith [min_le_left c1 c2])
      exact le_trans (min_le_min_left _ hmono) hbase
    · have hlt : n < k ^ 2 := by omega
      have hbase := h2 n k hk2 hkn hlt
      have hmono : (k : ℝ) ^ (1 + min c1 c2) ≤ (k : ℝ) ^ (1 + c2) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith [min_le_right c1 c2])
      exact le_trans (min_le_min_left _ hmono) hbase

end OMA.R_Erdos683_erdos_683_R4
