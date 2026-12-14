import FormalConjectures.ErdosProblems.«544»

/-!
Splits the `o(k)` difference bound `R(3, k + 1) - R(3, k) = o(k)` across even (`k = 2 * m`)
and odd (`k = 2 * m + 1`) indices.
-/

namespace OMA.R_Erdos544_erdos_544_parts_ii_R3

open Filter

/-- Little-o bound along even indices `k = 2 * m`. -/
def H1 : Prop :=
  (fun m : ℕ ↦ (SimpleGraph.classicalRamsey 3 (2 * m + 1) : ℝ) -
    (SimpleGraph.classicalRamsey 3 (2 * m) : ℝ)) =o[atTop] (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ))

/-- Little-o bound along odd indices `k = 2 * m + 1`. -/
def H2 : Prop :=
  (fun m : ℕ ↦ (SimpleGraph.classicalRamsey 3 (2 * m + 2) : ℝ) -
    (SimpleGraph.classicalRamsey 3 (2 * m + 1) : ℝ)) =o[atTop] (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ))

theorem main : H1 → H2 → type_of% @Erdos544.erdos_544.parts.ii := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 hc)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 hc)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun k hk => ?_⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact hN1 m (by omega)
  · exact hN2 m (by omega)

end OMA.R_Erdos544_erdos_544_parts_ii_R3
