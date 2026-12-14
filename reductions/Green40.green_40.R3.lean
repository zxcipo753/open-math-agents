import FormalConjectures.GreensOpenProblems.«40»

/-!
# Parity Split (`Even n` vs. `Odd n`) for Green's Open Problem 40 (`R3`)

Splits `Green40.green_40` (`Tendsto f atTop (𝓝 ⊤)`) into:
- `H1`: even integers (`n = 2 * k`),
- `H2`: odd integers (`n = 2 * k + 1`).

Recombines both subsequences via `Filter.tendsto_atTop`.
-/

namespace OMA.R_Green40_green_40_R3

open Filter Topology Green40

/-- Even-index divergence of `Green40.f`. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => f (2 * k)) atTop (𝓝 ⊤)

/-- Odd-index divergence of `Green40.f`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => f (2 * k + 1)) atTop (𝓝 ⊤)

theorem main : H1 → H2 → type_of% @Green40.green_40 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [Filter.tendsto_iff_forall_eventually_mem] at h1 h2 ⊢
  intro s hs
  rcases Filter.eventually_atTop.mp (h1 s hs) with ⟨K1, hK1⟩
  rcases Filter.eventually_atTop.mp (h2 s hs) with ⟨K2, hK2⟩
  refine Filter.eventually_atTop.mpr ⟨2 * max K1 K2 + 2, fun n hn => ?_⟩
  by_cases hev : n % 2 = 0
  · have hEq : 2 * (n / 2) = n := by omega
    have hm := hK1 (n / 2) (by omega)
    rwa [hEq] at hm
  · have hEq : 2 * (n / 2) + 1 = n := by omega
    have hm := hK2 (n / 2) (by omega)
    rwa [hEq] at hm

end OMA.R_Green40_green_40_R3
