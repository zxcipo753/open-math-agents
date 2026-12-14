import OMAStatements.S_erdos_796

/-!
# Reduce the Erdős-796 second-order asymptotic for `g 3 n` to upper-limit existence and oscillation vanishing of the normalized excess

Defines the normalized excess `excess n = (g 3 n - n log log n / log n) * (log n / n)`, proves
the exact reconstruction identity `g 3 n = (log log n / log n) * n + excess n * (n / log n)` for
all `n ≥ 3`, and reduces the existence of `(c, ε)` with `ε → 0` to finite upper-cluster-point
existence (`H1`) and matching asymptotic lower bound (`H2`, ruling out persistent oscillation).
-/

namespace OMA.R_erdos_796_R2

open Filter Topology
open OMA.S_erdos_796

/-- Normalized second-order excess of `g 3 n` at scale `n / log n`. -/
private noncomputable def excess (n : ℕ) : ℝ :=
  ((g 3 n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) *
    (Real.log (n : ℝ) / (n : ℝ))

private theorem reconstruction_identity {n : ℕ} (hn : 3 ≤ n) :
    (g 3 n : ℝ) =
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ) +
        excess n * ((n : ℝ) / Real.log (n : ℝ)) := by
  unfold excess
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1lt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos h1lt
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
  field_simp [hn_ne, hlog_ne]
  ring

private theorem tendsto_zero_of_abs_eventually_le {f : ℕ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, |f n| ≤ δ) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Filter.eventually_atTop.mp (h (ε / 2) (half_pos hε)) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hN n hn) (half_lt_self hε)

/-- Finite upper-limit (`limsup`) existence for the normalized excess `excess`. -/
def H1 : Prop :=
  ∃ L : ℝ,
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((g 3 n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) *
        (Real.log (n : ℝ) / (n : ℝ)) ≤ L + δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      L - δ ≤ ((g 3 n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) *
        (Real.log (n : ℝ) / (n : ℝ)))

/-- No persistent downward oscillation: every upper cluster point `L` of the normalized excess
is also an asymptotic lower bound. -/
def H2 : Prop :=
  ∀ L : ℝ,
    (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      L - δ ≤ ((g 3 n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) *
        (Real.log (n : ℝ) / (n : ℝ))) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      L - δ ≤ ((g 3 n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) *
        (Real.log (n : ℝ) / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_erdos_796.main := by
  intro h1 h2
  rcases h1 with ⟨L, hupper, hfreq⟩
  have hlower := h2 L hfreq
  let ε : ℕ → ℝ := fun n => excess n - L
  refine ⟨L, ε, ?_, ?_⟩
  · refine tendsto_zero_of_abs_eventually_le fun δ hδ => ?_
    filter_upwards [hupper δ hδ, hlower δ hδ] with n hup hlo
    rw [abs_le]
    dsimp [ε, excess]
    constructor <;> linarith
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hrec := reconstruction_identity hn
    have hadd : L + ε n = excess n := by dsimp [ε]; ring
    rw [hadd]
    exact hrec

end OMA.R_erdos_796_R2
