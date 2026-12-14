import FormalConjectures.ErdosProblems.«917»

/-!
Splits the asymptotic equivalence `f 6 n ~ n ^ 2 / 4` across even (`n = 2 * k`) and odd
(`n = 2 * k + 1`) vertex counts.
-/

namespace OMA.R_Erdos917_erdos_917_parts_ii_R3

open Filter Asymptotics Erdos917

/-- Asymptotic equivalence along even vertex counts `n = 2 * k`. -/
def H1 : Prop :=
  (fun k : ℕ ↦ (f 6 (2 * k) : ℝ)) ~[atTop] (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ) ^ 2 / 4)

/-- Asymptotic equivalence along odd vertex counts `n = 2 * k + 1`. -/
def H2 : Prop :=
  (fun k : ℕ ↦ (f 6 (2 * k + 1) : ℝ)) ~[atTop] (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) ^ 2 / 4)

theorem main : H1 → H2 → type_of% @Erdos917.erdos_917.parts.ii := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold Asymptotics.IsEquivalent at h1 h2 ⊢
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 hc)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 hc)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simpa only [Pi.sub_apply] using hN1 k (by omega)
  · simpa only [Pi.sub_apply] using hN2 k (by omega)

end OMA.R_Erdos917_erdos_917_parts_ii_R3
