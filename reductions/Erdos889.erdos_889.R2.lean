import FormalConjectures.ErdosProblems.«889»

/-!
Splits `Tendsto v₀ atTop (𝓝 ⊤)` across even (`n = 2 * k`) and odd (`n = 2 * k + 1`) starting
values using filter-neighborhood recombination (`Filter.tendsto_def`).
-/

namespace OMA.R_Erdos889_erdos_889_R2

open Filter Topology Erdos889

/-- Convergence to `⊤` along even integers `n = 2 * k`. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => v₀ (2 * k)) atTop (𝓝 ⊤)

/-- Convergence to `⊤` along odd integers `n = 2 * k + 1`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => v₀ (2 * k + 1)) atTop (𝓝 ⊤)

theorem main : H1 → H2 → type_of% @Erdos889.erdos_889 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Filter.tendsto_def] at h1 h2 ⊢
  intro s hs
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 s hs)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 s hs)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_Erdos889_erdos_889_R2
