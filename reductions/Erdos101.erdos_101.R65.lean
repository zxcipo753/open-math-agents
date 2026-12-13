import FormalConjectures.ErdosProblems.«101»

/-!
# Parity Subsequence Split for Erdős Problem 101 (`Erdos101.erdos_101.R65`)

Splits `(fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ 2)` into
the even-cardinality subsequence (`n = 2 * k`, `H1`) and the odd-cardinality subsequence
(`n = 2 * k + 1`, `H2`), recombining via `Asymptotics.isLittleO_iff`.
-/

open Erdos101 Filter Asymptotics

namespace OMA.R_Erdos101_erdos_101_R65

/-- Even-cardinality subsequence (`n = 2 * k`) of Erdős Problem 101. -/
def H1 : Prop :=
  (fun k : ℕ => (numLinesWithFourPointMax (2 * k) : ℝ)) =o[atTop]
    (fun k : ℕ => ((2 * k : ℕ) : ℝ) ^ 2)

/-- Odd-cardinality subsequence (`n = 2 * k + 1`) of Erdős Problem 101. -/
def H2 : Prop :=
  (fun k : ℕ => (numLinesWithFourPointMax (2 * k + 1) : ℝ)) =o[atTop]
    (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  have hev1 := h1 hc
  have hev2 := h2 hc
  rw [Filter.eventually_atTop] at hev1 hev2 ⊢
  obtain ⟨N₁, hN₁⟩ := hev1
  obtain ⟨N₂, hN₂⟩ := hev2
  refine ⟨2 * max N₁ N₂ + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : n = 2 * k := by omega
    rw [h2k]
    exact hN₁ k (by omega)
  · rw [hk]
    exact hN₂ k (by omega)

end OMA.R_Erdos101_erdos_101_R65
