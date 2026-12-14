import FormalConjectures.ErdosProblems.«323»

/-!
# Single-Power and Parity-of-Degree Split of Erdos Problem 323 (Part ii)

Separates the `m = 1` single `k`-th power case from `2 ≤ m < k` split into even degree `k`
and odd degree `k`.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R3

open Filter Erdos323

/-- Single `k`-th powers (`m = 1`, `k ≥ 2`). -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k 1 x : ℝ))

/-- Even degree `k` with `2 ≤ m < k`. -/
def H2 : Prop :=
  ∀ k m : ℕ, 2 ≤ m → m < k → Even k →
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k m x : ℝ))

/-- Odd degree `k` with `2 ≤ m < k`. -/
def H3 : Prop :=
  ∀ k m : ℕ, 2 ≤ m → m < k → Odd k →
    (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (f k m x : ℝ))

theorem main : H1 → H2 → H3 → type_of% @Erdos323.erdos_323.parts.ii := by
  intro h1 h2 h3 k m hm hmk
  by_cases hm1 : m = 1
  · subst hm1
    simpa using h1 k (by omega)
  · rcases Nat.even_or_odd k with hev | hodd
    · exact h2 k m (by omega) hmk hev
    · exact h3 k m (by omega) hmk hodd

end OMA.R_Erdos323_erdos_323_parts_ii_R3
