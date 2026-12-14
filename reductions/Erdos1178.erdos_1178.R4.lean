import FormalConjectures.ErdosProblems.«1178»

/-!
# Uniformity-3, Edge-3, and General Split of Erdos Problem 1178

Separates the flagship 3-uniform Brown-Erdos-Sos regime `r = 3` (simplifying the threshold
to `e + 3`), the 3-edge higher-uniformity regime `r ≥ 4, e = 3` (simplifying to `3 * r - 3`),
and the general regime `r ≥ 4, e ≥ 4`.
-/

namespace OMA.R_Erdos1178_erdos_1178_R4

/-- 3-uniform hypergraphs `r = 3` (`e ≥ 3`), with simplified threshold `e + 3`. -/
def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    Hypergraph.sparseConfigurationThreshold 3 e = ((e + 3 : ℕ) : ℕ∞)

/-- 3-edge higher-uniformity hypergraphs `r ≥ 4, e = 3`, with simplified threshold `3 * r - 3`. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    Hypergraph.sparseConfigurationThreshold r 3 = ((3 * r - 3 : ℕ) : ℕ∞)

/-- General regime `4 ≤ r` and `4 ≤ e`. -/
def H3 : Prop :=
  ∀ r e : ℕ, 4 ≤ r → 4 ≤ e →
    Hypergraph.sparseConfigurationThreshold r e = (((r - 2) * e + 3 : ℕ) : ℕ∞)

theorem main : H1 → H2 → H3 → type_of% @Erdos1178.erdos_1178 := by
  intro h1 h2 h3 r e hr he
  by_cases hr3 : r = 3
  · subst hr3
    have hsimp : (3 - 2) * e + 3 = e + 3 := by omega
    rw [hsimp]
    exact h1 e he
  · by_cases he3 : e = 3
    · subst he3
      have hsimp : (r - 2) * 3 + 3 = 3 * r - 3 := by omega
      rw [hsimp]
      exact h2 r (by omega)
    · exact h3 r e (by omega) (by omega)

end OMA.R_Erdos1178_erdos_1178_R4
