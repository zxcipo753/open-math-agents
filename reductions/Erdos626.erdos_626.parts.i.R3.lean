import FormalConjectures.ErdosProblems.«626»

/-!
# Reduce Erdős Problem 626(i) to finite upper-limit existence and oscillation vanishing for `g k n / log n`

Proves the real-analysis convergence criterion showing that a sequence converges to a finite limit
`L` whenever `L` is an upper cluster point (asymptotic upper bound and frequent lower witness) and
every upper cluster point is also an asymptotic lower bound. Decomposes convergence of
`g k n / log n` (`k ≥ 4`) into finite `limsup` existence (`H1`, corresponding to the `O(log n)`
girth upper bound) and lower-bound matching (`H2`, ruling out oscillation between high and low
girth ratios).
-/

namespace OMA.R_Erdos626_erdos_626_parts_i_R3

open Filter Topology Erdos626

private theorem tendsto_of_upper_and_lower {u : ℕ → ℝ} {L : ℝ}
    (hup : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, u n ≤ L + δ)
    (hlo : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, L - δ ≤ u n) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, |u n - L| ≤ ε / 2 := by
    filter_upwards [hup (ε / 2) (half_pos hε), hlo (ε / 2) (half_pos hε)] with n hu hl
    rw [abs_le]
    constructor <;> linarith
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hN n hn) (half_lt_self hε)

/-- Finite upper-limit (`limsup`) existence for `(g k n : ℝ) / Real.log n` for every `k ≥ 4`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ L : ℝ,
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (g k n : ℝ) / Real.log n ≤ L + δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, L - δ ≤ (g k n : ℝ) / Real.log n)

/-- Matching asymptotic lower bound: every upper cluster point of `(g k n : ℝ) / Real.log n`
(`k ≥ 4`) is also an asymptotic lower bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ L : ℝ,
    (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, L - δ ≤ (g k n : ℝ) / Real.log n) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, L - δ ≤ (g k n : ℝ) / Real.log n

theorem main : H1 → H2 → type_of% @Erdos626.erdos_626.parts.i := by
  intro h1 h2 k hk
  rcases h1 k hk with ⟨L, hup, hfreq⟩
  exact ⟨L, tendsto_of_upper_and_lower hup (h2 k hk L hfreq)⟩

end OMA.R_Erdos626_erdos_626_parts_i_R3
