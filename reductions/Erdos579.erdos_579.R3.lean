import FormalConjectures.ErdosProblems.«579»

/-!
# Reduce Erdős Problem 579 by discharging `δ ≥ 1/2` via the complete-graph edge ceiling and splitting at the EHSS threshold `δ = 1/8`

Proves unconditionally that every simple graph on `n ≥ 1` vertices has strictly fewer than `n² / 2`
edges (via `2 * G.edgeFinset.card ≤ n * (n - 1)` from the degree handshaking sum), thereby
discharging all `δ ≥ 1/2` directly. Splits the non-vacuous density range `(0, 1/2)` at the exact
Erdős–Hajnal–Sós–Szemerédi threshold into the solved large-density regime `1/8 < δ < 1/2` (`H1`)
and the open sparse regime `0 < δ ≤ 1/8` (`H2`).
-/

namespace OMA.R_Erdos579_erdos_579_R3

open Filter Erdos579
open scoped Classical

private theorem edgeFinset_card_lt_half_sq {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (G.edgeFinset.card : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
  have hdeg_le : ∀ v : Fin n, G.degree v ≤ n - 1 := by
    intro v
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
    calc G.degree v = (G.neighborFinset v).card := rfl
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ v)]
  have hhand : 2 * G.edgeFinset.card ≤ n * (n - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc ∑ v : Fin n, G.degree v
        ≤ ∑ _v : Fin n, (n - 1) := Finset.sum_le_sum fun v _ => hdeg_le v
      _ = n * (n - 1) := by simp
  have hstrict : 2 * G.edgeFinset.card < n * n := by
    have hlt : n * (n - 1) < n * n := by
      have : n - 1 < n := by omega
      exact Nat.mul_lt_mul_of_pos_left this (by omega)
    exact lt_of_le_of_lt hhand hlt
  have hstrict_r : (2 : ℝ) * (G.edgeFinset.card : ℝ) < (n : ℝ) ^ 2 := by
    have hcast : ((2 * G.edgeFinset.card : ℕ) : ℝ) < ((n * n : ℕ) : ℝ) := by exact_mod_cast hstrict
    push_cast at hcast
    linarith
  linarith

/-- EHSS large-density regime (`1/8 < δ < 1/2`): octahedron-free graphs on `n` vertices with at
least `δ n²` edges have linear independence number. -/
def H1 : Prop :=
  ∀ δ : ℝ, 1 / 8 < δ → δ < 1 / 2 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), octahedron.Free G →
      δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
        c * n ≤ (G.indepNum : ℝ)

/-- Sparse-density regime (`0 < δ ≤ 1/8`): octahedron-free graphs on `n` vertices with at least
`δ n²` edges have linear independence number. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), octahedron.Free G →
      δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
        c * n ≤ (G.indepNum : ℝ)

theorem main : H1 → H2 → type_of% @Erdos579.erdos_579 := by
  intro h1 h2 δ hδ
  by_cases hbig : 1 / 2 ≤ δ
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn G _ hedge
    exfalso
    have hlt := edgeFinset_card_lt_half_sq hn G
    have hle : (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbig (sq_nonneg _)
    linarith
  · push Not at hbig
    by_cases hmid : 1 / 8 < δ
    · exact h1 δ hmid hbig
    · exact h2 δ hδ (not_lt.mp hmid)

end OMA.R_Erdos579_erdos_579_R3
