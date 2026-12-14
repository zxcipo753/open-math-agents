import FormalConjectures.ErdosProblems.«413»

/-!
# Reduction for Erdős Problem 413, Part (i)

We unconditionally prove the local barrier obstruction: every `ω`-barrier `n ≥ 2` must
satisfy `ω (n - 1) ≤ 1` (setting `m = n - 1` in `m + ω m ≤ n`). We decompose the infinitude
of `ω`-barriers into two stages:
* `H1`: infinitely many `n ≥ 2` satisfying the local barrier conditions at `n - 1` and `n - 2`,
* `H2`: upgrading `H1` to infinitely many global `ω`-barriers `n ≥ 2` with `ω (n - 1) ≤ 1`.
-/

namespace OMA.R_Erdos413_erdos_413_parts_i_R2

open scoped ArithmeticFunction.omega

private lemma omega_pred_le_one {n : ℕ} (hn : 2 ≤ n)
    (hbar : Erdos413.IsBarrier (fun m => (ω m : ℝ)) n) : ω (n - 1) ≤ 1 := by
  have h := hbar (n - 1) (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) + (ω (n - 1) : ℝ) ≤ (n : ℝ) := h
  have hnat : (n - 1) + ω (n - 1) ≤ n := by exact_mod_cast hcast
  omega

def H1 : Prop :=
  { n : ℕ | 2 ≤ n ∧ ω (n - 1) ≤ 1 ∧ ω (n - 2) ≤ 2 }.Infinite

def H2 : Prop :=
  ({ n : ℕ | 2 ≤ n ∧ ω (n - 1) ≤ 1 ∧ ω (n - 2) ≤ 2 }.Infinite) → { n : ℕ | 2 ≤ n ∧ ω (n - 1) ≤ 1 ∧ Erdos413.IsBarrier (fun m => (ω m : ℝ)) n }.Infinite

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.parts.i := by
  intro h1 h2
  apply (h2 h1).mono
  intro n ⟨hn, _, hbar⟩
  have _ := omega_pred_le_one hn hbar
  exact hbar

end OMA.R_Erdos413_erdos_413_parts_i_R2
