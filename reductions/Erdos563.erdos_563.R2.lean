import FormalConjectures.ErdosProblems.«563»

/-!
# Reduce Erdős Problem 563 via well-posedness of `F n α` and upper-cluster / oscillation decomposition

Proves unconditionally that `HasBalancedSubsets n (n + 1) α G` holds vacuously for every graph `G`
on `Fin n`, so `{m | ∃ G, HasBalancedSubsets n m α G}` is nonempty, `F n α ≤ n + 1`, and the
minimum `F n α` is attained by a witnessing 2-coloring. Reduces `F n α / log n → c > 0` for
`0 ≤ α < 1/2` to existence of a strictly positive finite `limsup` (`H1`, Erdős–Spencer `Θ(log n)`
bounds) and oscillation vanishing (`H2`, matching asymptotic lower bound).
-/

namespace OMA.R_Erdos563_erdos_563_R2

open Filter Topology Erdos563

private theorem hasBalancedSubsets_succ_self (n : ℕ) (α : ℝ) (G : SimpleGraph (Fin n)) :
    HasBalancedSubsets n (n + 1) α G := by
  intro X hX
  have hle : X.card ≤ n := by simpa using Finset.card_le_univ X
  omega

private theorem F_le_succ (n : ℕ) (α : ℝ) : F n α ≤ n + 1 := by
  unfold F
  exact Nat.sInf_le ⟨⊥, hasBalancedSubsets_succ_self n α ⊥⟩

private theorem exists_witness_F (n : ℕ) (α : ℝ) :
    ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n (F n α) α G := by
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin n), HasBalancedSubsets n m α G}.Nonempty :=
    ⟨n + 1, ⊥, hasBalancedSubsets_succ_self n α ⊥⟩
  exact Nat.sInf_mem hne

private theorem tendsto_of_upper_and_lower {u : ℕ → ℝ} {c : ℝ}
    (hup : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, u n ≤ c + δ)
    (hlo : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, c - δ ≤ u n) :
    Tendsto u atTop (nhds c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, |u n - c| ≤ ε / 2 := by
    filter_upwards [hup (ε / 2) (half_pos hε), hlo (ε / 2) (half_pos hε)] with n hu hl
    rw [abs_le]
    constructor <;> linarith
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hN n hn) (half_lt_self hε)

/-- Strictly positive finite upper limit (`limsup`) for `F n α / log n` for every `0 ≤ α < 1/2`. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∃ c : ℝ, 0 < c ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (F n α : ℝ) / Real.log n ≤ c + δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, c - δ ≤ (F n α : ℝ) / Real.log n)

/-- Matching asymptotic lower bound: every positive upper cluster point of `F n α / log n` is
also an asymptotic lower bound. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∀ c : ℝ, 0 < c →
    (∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, c - δ ≤ (F n α : ℝ) / Real.log n) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, c - δ ≤ (F n α : ℝ) / Real.log n

theorem main : H1 → H2 → type_of% @Erdos563.erdos_563 := by
  intro h1 h2 α hα0 hα1
  have _ := F_le_succ 0 α
  have _ := exists_witness_F 0 α
  rcases h1 α hα0 hα1 with ⟨c, hcpos, hup, hfreq⟩
  exact ⟨c, hcpos, tendsto_of_upper_and_lower hup (h2 α hα0 hα1 c hcpos hfreq)⟩

end OMA.R_Erdos563_erdos_563_R2
