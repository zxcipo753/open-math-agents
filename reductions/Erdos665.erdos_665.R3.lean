import FormalConjectures.ErdosProblems.«665»

/-!
Splits the pairwise balanced design block-size bound across even (`n = 2 * k`) and odd
(`n = 2 * k + 1`) ground-set sizes with `max C₁ C₂` constant recombination.
-/

namespace OMA.R_Erdos665_erdos_665_R3

open Filter

/-- Even ground-set sizes `n = 2 * k`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∃ H : Finset (Finset (Fin (2 * k))), H.IsPairwiseBalancedDesign ∧
      ∀ e ∈ H, e.card < 2 * k ∧ Real.sqrt (2 * k : ℕ) - C < e.card

/-- Odd ground-set sizes `n = 2 * k + 1`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∃ H : Finset (Finset (Fin (2 * k + 1))), H.IsPairwiseBalancedDesign ∧
      ∀ e ∈ H, e.card < 2 * k + 1 ∧ Real.sqrt (2 * k + 1 : ℕ) - C < e.card

theorem main : H1 → H2 → type_of% @Erdos665.erdos_665 := by
  intro h1 h2
  obtain ⟨C1, hC1, hE⟩ := h1
  obtain ⟨C2, hC2, hO⟩ := h2
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hE
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hO
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _),
    Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨H, hPBD, hcard⟩ := hN1 k (by omega)
    refine ⟨H, hPBD, fun e he => ⟨(hcard e he).1, ?_⟩⟩
    have := (hcard e he).2
    have hle : C1 ≤ max C1 C2 := le_max_left _ _
    linarith
  · obtain ⟨H, hPBD, hcard⟩ := hN2 k (by omega)
    refine ⟨H, hPBD, fun e he => ⟨(hcard e he).1, ?_⟩⟩
    have := (hcard e he).2
    have hle : C2 ≤ max C1 C2 := le_max_right _ _
    linarith

end OMA.R_Erdos665_erdos_665_R3
