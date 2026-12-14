import FormalConjectures.ErdosProblems.«782»

/-!
Unconditionally discharges `k ≤ 3` via the square arithmetic progression `1, 25, 49`
(`Erdos782.containsQuasiProgression_squares_three`) and splits `k ≥ 4` across even (`H1`)
and odd (`H2`) lengths with diameter `max C₁ C₂`.
-/

namespace OMA.R_Erdos782_erdos_782_parts_i_R2

open Erdos782

/-- Even quasi-progression lengths `4 ≤ k`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 4 ≤ k → Even k →
    ContainsQuasiProgression {n : ℕ | IsSquare n} C k

/-- Odd quasi-progression lengths `5 ≤ k`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 5 ≤ k → Odd k →
    ContainsQuasiProgression {n : ℕ | IsSquare n} C k

theorem main : H1 → H2 → type_of% @Erdos782.erdos_782.parts.i := by
  intro h1 h2
  obtain ⟨C1, hC1, hE⟩ := h1
  obtain ⟨C2, hC2, hO⟩ := h2
  set C : ℕ := max C1 C2
  have hmono : ∀ {c1 c2 k1 k2 : ℕ}, c1 ≤ c2 → k1 ≤ k2 →
      ContainsQuasiProgression {n : ℕ | IsSquare n} c1 k2 →
      ContainsQuasiProgression {n : ℕ | IsSquare n} c2 k1 := by
    rintro c1 c2 k1 k2 hc hk ⟨x, d, hd, hsq, hstep⟩
    refine ⟨x, d, hd, fun i hi => hsq i (lt_of_lt_of_le hi hk), fun i hi => ?_⟩
    have hs := hstep i (lt_of_lt_of_le hi hk)
    exact ⟨hs.1, le_trans hs.2 (by omega)⟩
  refine ⟨C, lt_of_lt_of_le hC1 (le_max_left _ _), fun k => ?_⟩
  by_cases hk3 : k ≤ 3
  · exact hmono (Nat.zero_le C) hk3 Erdos782.containsQuasiProgression_squares_three
  · rcases Nat.even_or_odd k with hev | hodd
    · have ⟨_m_eo, _hm_eo⟩ := hev
      exact hmono (le_max_left C1 C2) le_rfl (hE k (by omega) hev)
    · have ⟨_m_eo, _hm_eo⟩ := hodd
      exact hmono (le_max_right C1 C2) le_rfl (hO k (by omega) hodd)

end OMA.R_Erdos782_erdos_782_parts_i_R2
