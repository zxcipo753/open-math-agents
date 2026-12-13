import FormalConjectures.Wikipedia.RudinsConjecture

/-!
# Parity Subsequence Split (`N = 2k` vs. `N = 2k + 1`) for Rudin's Conjecture (`R2`)

Splits `(fun N : ℕ => (Qmax N : ℝ)) =O[atTop] (fun N : ℕ => Real.sqrt N)` into even progression
lengths (`H1`) and odd progression lengths (`H2`), recombining via `Asymptotics.isBigO_iff`.
-/

open Filter Asymptotics RudinsConjecture

namespace OMA.R_RudinsConjecture_rudins_conjecture_R2

/-- Rudin's `O(√N)` bound along even progression lengths (`N = 2 * k`). -/
def H1 : Prop :=
  (fun k : ℕ => (Qmax (2 * k) : ℝ)) =O[atTop] fun k : ℕ => Real.sqrt (2 * k : ℕ)

/-- Rudin's `O(√N)` bound along odd progression lengths (`N = 2 * k + 1`). -/
def H2 : Prop :=
  (fun k : ℕ => (Qmax (2 * k + 1) : ℝ)) =O[atTop] fun k : ℕ => Real.sqrt (2 * k + 1 : ℕ)

theorem main : H1 → H2 → type_of% @RudinsConjecture.rudins_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [Asymptotics.isBigO_iff] at h1 h2 ⊢
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  rw [Filter.eventually_atTop] at hC₁ hC₂
  obtain ⟨N₁, hN₁⟩ := hC₁
  obtain ⟨N₂, hN₂⟩ := hC₂
  refine ⟨max C₁ C₂, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max N₁ N₂ + 1, fun N hN => ?_⟩
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : N = 2 * k := by omega
    rw [h2k]
    exact (hN₁ k (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [hk]
    exact (hN₂ k (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end OMA.R_RudinsConjecture_rudins_conjecture_R2
