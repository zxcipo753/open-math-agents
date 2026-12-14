import FormalConjectures.ErdosProblems.«98»

/-!
# Reduce Erdős Problem 98 (`h(n) / n → ∞`) via dyadic monotone interpolation to powers of two

Proves a general dyadic interpolation theorem: whenever `h : ℕ → ℕ` is eventually monotone (`H1`)
and satisfies `h(2^k) / 2^k → ∞` along powers of two (`H2`), bracketing any large `n` by
`2^(Nat.log 2 n) ≤ n < 2^(Nat.log 2 n + 1)` yields `h(n) / n ≥ (1/2) * (h(2^k) / 2^k) → ∞`.
-/

namespace OMA.R_Erdos98_erdos_98_R2

open Filter Erdos98

private theorem dyadic_ratio_lower {h : ℕ → ℕ} {N₀ n : ℕ}
    (hmono : ∀ a b : ℕ, N₀ ≤ a → a ≤ b → h a ≤ h b)
    (hn_pos : 1 ≤ n) (hlog_ge : N₀ ≤ 2 ^ Nat.log 2 n) :
    (1 / 2 : ℝ) * ((h (2 ^ Nat.log 2 n) : ℝ) / ((2 ^ Nat.log 2 n : ℕ) : ℝ)) ≤
      (h n : ℝ) / (n : ℝ) := by
  let k := Nat.log 2 n
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hh : h (2 ^ k) ≤ h n := hmono (2 ^ k) n hlog_ge hle
  have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_le_2p : (n : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact_mod_cast hnat
  have hnum : (h (2 ^ k) : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hh
  have hdiv1 : (h (2 ^ k) : ℝ) / (2 * ((2 ^ k : ℕ) : ℝ)) ≤ (h (2 ^ k) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_rpos hn_le_2p
  have hdiv2 : (h (2 ^ k) : ℝ) / (n : ℝ) ≤ (h n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hnum hn_rpos.le
  have hlhs : (1 / 2 : ℝ) * ((h (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
      (h (2 ^ k) : ℝ) / (2 * ((2 ^ k : ℕ) : ℝ)) := by ring
  linarith

/-- Eventual monotonicity of `h(n)` for sufficiently large `n`. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ m n : ℕ, N₀ ≤ m → m ≤ n → h m ≤ h n

/-- Superlinear growth of `h(n)` along dyadic powers `n = 2^k`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (h (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos98.erdos_98 := by
  intro h1 h2
  rcases h1 with ⟨N₀, hmono⟩
  unfold H2 at h2
  rw [Filter.tendsto_atTop_atTop] at h2 ⊢
  intro M
  rcases h2 (2 * M) with ⟨K, hK⟩
  let K' : ℕ := max K (Nat.log 2 (max 1 N₀) + 1)
  refine ⟨max 1 (2 ^ K'), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pow : 2 ^ K' ≤ n := le_trans (le_max_right _ _) hn
  have hlog_ge_K' : K' ≤ Nat.log 2 n := by
    have h := Nat.log_mono_right (b := 2) hn_pow
    rwa [Nat.log_pow (by omega : 1 < 2)] at h
  have hlog_ge_K : K ≤ Nat.log 2 n := le_trans (le_max_left _ _) hlog_ge_K'
  have hpow_ge_N0 : N₀ ≤ 2 ^ Nat.log 2 n := by
    have h1l : Nat.log 2 (max 1 N₀) + 1 ≤ Nat.log 2 n := le_trans (le_max_right _ _) hlog_ge_K'
    have h2l : max 1 N₀ < 2 ^ (Nat.log 2 (max 1 N₀) + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) (max 1 N₀)
    have h3l : 2 ^ (Nat.log 2 (max 1 N₀) + 1) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by omega) h1l
    have h4l : N₀ ≤ max 1 N₀ := le_max_right _ _
    omega
  have hstep := dyadic_ratio_lower hmono hn1 hpow_ge_N0
  have hbig := hK (Nat.log 2 n) hlog_ge_K
  linarith

end OMA.R_Erdos98_erdos_98_R2
