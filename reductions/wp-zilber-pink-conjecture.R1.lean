import OMAStatements.S_wp_zilber_pink_conjecture

/-!
# Unconditional `n = 0` Discharge and Low-Dimensional (`1 ≤ n ≤ 2`) vs. Higher-Dimensional (`3 ≤ n`) Torus Split for `wp-zilber-pink-conjecture`

Unconditionally proves the `n = 0` case (since `Torus 0 = Fin 0 → ℂˣ` is finite, so
`Set (Torus 0)` is finite and every subset of it is finite).
Splits the Zilber–Pink conjecture for algebraic tori `𝔾ₘⁿ` (`1 ≤ n`) cleanly into:
- `H1`: low-dimensional tori `1 ≤ n ≤ 2` (`𝔾ₘ` and `𝔾ₘ²`, covering Lang / Manin–Mumford);
- `H2`: higher-dimensional tori `3 ≤ n`.
-/

namespace OMA.R_wp_zilber_pink_conjecture_R1

open OMA.S_wp_zilber_pink_conjecture

/-- Zilber–Pink conjecture in low-dimensional algebraic tori (`1 ≤ n ≤ 2`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (V : Set (Torus n)), 1 ≤ n → n ≤ 2 → IsClosed V → IsIrreducible V →
    {W : Set (Torus n) | IsMaximalAtypical V W}.Finite

/-- Zilber–Pink conjecture in higher-dimensional algebraic tori (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (V : Set (Torus n)), 3 ≤ n → IsClosed V → IsIrreducible V →
    {W : Set (Torus n) | IsMaximalAtypical V W}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_wp_zilber_pink_conjecture.main := by
  intro hlo hhi n V hcl hirr
  by_cases hn0 : n = 0
  · subst hn0
    have _ : Finite (Torus 0) := inferInstanceAs (Finite (Fin 0 → ℂˣ))
    exact Set.toFinite _
  · by_cases hn2 : n ≤ 2
    · exact hlo n V (by omega) hn2 hcl hirr
    · exact hhi n V (by omega) hcl hirr

end OMA.R_wp_zilber_pink_conjecture_R1
