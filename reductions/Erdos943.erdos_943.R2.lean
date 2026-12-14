import FormalConjectures.ErdosProblems.«943»

/-!
Splits the powerful-number additive representation bound across even (`n = 2 * k`) and
odd (`n = 2 * k + 1`) integers with interleaved `o(1)` exponent recombination.
-/

namespace OMA.R_Erdos943_erdos_943_R2

open AdditiveCombinatorics Nat Filter

/-- Representation bound along even integers `n = 2 * k`. -/
def H1 : Prop :=
  ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k in atTop,
    (sumRep Powerful (2 * k) : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ (o k)

/-- Representation bound along odd integers `n = 2 * k + 1`. -/
def H2 : Prop :=
  ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k in atTop,
    (sumRep Powerful (2 * k + 1) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (o k)

theorem main : H1 → H2 → type_of% @Erdos943.erdos_943 := by
  intro h1 h2
  obtain ⟨o1, ho1, hE⟩ := h1
  obtain ⟨o2, ho2, hO⟩ := h2
  classical
  let o : ℕ → ℝ := fun n => if Even n then o1 (n / 2) else o2 (n / 2)
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff] at ho1 ho2 ⊢
    intro c hc
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (ho1 hc)
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (ho2 hc)
    refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k) / 2 = k := by omega
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [o, hev, hdiv] using hN1 k (by omega)
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simpa [o, hnev, hdiv] using hN2 k (by omega)
  · obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hE
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hO
    refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k) / 2 = k := by omega
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [o, hev, hdiv] using hN1 k (by omega)
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simpa [o, hnev, hdiv] using hN2 k (by omega)

end OMA.R_Erdos943_erdos_943_R2
