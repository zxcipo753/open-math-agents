import OMAStatements.S_wp_values_of_g_k_and_g_k_in_waring_s_problem

/-!
# Exact Proofs of `g(1) = 1` and `G(1) = 1`, and `g(k)` vs. `G(k)` Decomposition for Waring's Problem

Unconditionally proves `g 1 = 1` and `G 1 = 1` from the definition of `IsSumOfPowers` (every
positive `n` is `[n]` of length `1`, while no positive `n` is a sum of `0` powers), and
decomposes `wp-values-of-g-k-and-g-k-in-waring-s-problem` into:
- `H1`: the `g(k)` suite (exact values `g 2` through `g 7`, Euler's lower bound
  `2^k + q k - 2 ≤ g k`, and the three-case Dickson–Pillai–Rubugunday–Niven formula);
- `H2`: the `G(k)` suite (`G 2 = 4`, `G 4 = 16`, `∀ k, G k ≤ g k`, the five lower-bound families,
  and the table bounds for `G 3` through `G 20`).
-/

namespace OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1

open OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem

private lemma isSumOfPowers_one (n : ℕ) : IsSumOfPowers 1 1 n :=
  ⟨[n], by simp, by simp⟩

private lemma not_isSumOfPowers_zero {k n : ℕ} (hn : 0 < n) : ¬ IsSumOfPowers k 0 n := by
  rintro ⟨l, hlen, hsum⟩
  have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  subst hl
  simp at hsum
  omega

private lemma g_one_eq : g 1 = 1 := by
  unfold g
  have h1 : 1 ∈ { s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers 1 s n } :=
    fun n _ => isSumOfPowers_one n
  have hle : sInf { s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers 1 s n } ≤ 1 := Nat.sInf_le h1
  have hmem := Nat.sInf_mem (s := { s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers 1 s n }) ⟨1, h1⟩
  have hne0 : sInf { s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers 1 s n } ≠ 0 := by
    intro h0
    rw [h0] at hmem
    exact not_isSumOfPowers_zero (k := 1) (n := 1) one_pos (hmem 1 one_pos)
  omega

private lemma G_one_eq : G 1 = 1 := by
  unfold G
  have h1 : 1 ∈ { s : ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 1 s n } :=
    ⟨0, fun n _ => isSumOfPowers_one n⟩
  have hle : sInf { s : ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 1 s n } ≤ 1 := Nat.sInf_le h1
  have hmem := Nat.sInf_mem
    (s := { s : ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 1 s n }) ⟨1, h1⟩
  have hne0 : sInf { s : ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 1 s n } ≠ 0 := by
    intro h0
    rw [h0] at hmem
    obtain ⟨N, hN⟩ := hmem
    exact not_isSumOfPowers_zero (k := 1) (n := N + 1) (by omega) (hN (N + 1) (by omega))
  omega

/-- The `g(k)` suite of Waring's problem (`g 2..g 7`, Euler lower bound, and the three-case formula). -/
def H1 : Prop :=
  g 2 = 4 ∧ g 3 = 9 ∧ g 4 = 19 ∧ g 5 = 37 ∧ g 6 = 73 ∧ g 7 = 143 ∧
  (∀ k ≥ 1, 2 ^ k + q k - 2 ≤ g k) ∧
  (∀ k, q k + r k ≤ 2 ^ k → g k = 2 ^ k + q k - 2) ∧
  (∀ k, q k + r k > 2 ^ k → q k * d k + q k + d k = 2 ^ k → g k = 2 ^ k + q k + d k - 2) ∧
  (∀ k, q k + r k > 2 ^ k → q k * d k + q k + d k > 2 ^ k → g k = 2 ^ k + q k + d k - 3)

/-- The `G(k)` suite of Waring's problem (`G 2`, `G 4`, `G k ≤ g k`, lower bounds, and table bounds). -/
def H2 : Prop :=
  G 2 = 4 ∧ G 4 = 16 ∧
  (∀ k, G k ≤ g k) ∧
  (∀ r ≥ 2, 2 ^ (r + 2) ≤ G (2 ^ r)) ∧
  (∀ r, 2 ^ (r + 2) ≤ G (3 * 2 ^ r)) ∧
  (∀ p r, Nat.Prime p → 2 < p → p ^ (r + 1) ≤ G (p ^ r * (p - 1))) ∧
  (∀ p r, Nat.Prime p → 2 < p → (p ^ (r + 1) - 1) / 2 ≤ G (p ^ r * ((p - 1) / 2))) ∧
  (∀ k ≥ 2, k + 1 ≤ G k) ∧
  (4 ≤ G 3 ∧ G 3 ≤ 7) ∧ (6 ≤ G 5 ∧ G 5 ≤ 17) ∧ (9 ≤ G 6 ∧ G 6 ≤ 24) ∧
  (8 ≤ G 7 ∧ G 7 ≤ 33) ∧ (32 ≤ G 8 ∧ G 8 ≤ 42) ∧ (13 ≤ G 9 ∧ G 9 ≤ 50) ∧
  (12 ≤ G 10 ∧ G 10 ≤ 59) ∧ (12 ≤ G 11 ∧ G 11 ≤ 67) ∧ (16 ≤ G 12 ∧ G 12 ≤ 76) ∧
  (14 ≤ G 13 ∧ G 13 ≤ 84) ∧ (15 ≤ G 14 ∧ G 14 ≤ 92) ∧ (16 ≤ G 15 ∧ G 15 ≤ 100) ∧
  (64 ≤ G 16 ∧ G 16 ≤ 109) ∧ (18 ≤ G 17 ∧ G 17 ≤ 117) ∧ (27 ≤ G 18 ∧ G 18 ≤ 125) ∧
  (20 ≤ G 19 ∧ G 19 ≤ 134) ∧ (25 ≤ G 20 ∧ G 20 ≤ 142)

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem.main := by
  rintro ⟨hg2, hg3, hg4, hg5, hg6, hg7, heul, hf1, hf2, hf3⟩ hG
  exact ⟨g_one_eq, hg2, hg3, hg4, hg5, hg6, hg7, heul, hf1, hf2, hf3, G_one_eq, hG⟩

end OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1
