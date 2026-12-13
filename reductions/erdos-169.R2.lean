import OMAStatements.S_erdos_169

/-!
# Parity Subsequence Split (`k = 2m` vs. `k = 2m + 1`) for Erdős Problem 169 (`R2`)

Splits `Filter.Tendsto (fun k => f k / ENNReal.ofReal (Real.log (W k))) atTop (nhds ⊤)` into
even progression lengths (`H1`) and odd progression lengths (`H2`), recombining via
`ENNReal.tendsto_atTop`.
-/

open Filter OMA.S_erdos_169

namespace OMA.R_erdos_169_R2

/-- Divergence to `⊤` along even progression lengths `k = 2 * m`. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ => f (2 * m) / ENNReal.ofReal (Real.log (W (2 * m)))) atTop (nhds (⊤ : ENNReal))

/-- Divergence to `⊤` along odd progression lengths `k = 2 * m + 1`. -/
def H2 : Prop :=
  Tendsto (fun m : ℕ => f (2 * m + 1) / ENNReal.ofReal (Real.log (W (2 * m + 1)))) atTop (nhds (⊤ : ENNReal))

theorem main : H1 → H2 → type_of% @OMA.S_erdos_169.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [ENNReal.tendsto_nhds_top_iff_nnreal] at h1 h2 ⊢
  intro b
  have hev1 := h1 b
  have hev2 := h2 b
  rw [Filter.eventually_atTop] at hev1 hev2 ⊢
  obtain ⟨N₁, hN₁⟩ := hev1
  obtain ⟨N₂, hN₂⟩ := hev2
  refine ⟨2 * max N₁ N₂ + 1, fun k hk => ?_⟩
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : k = 2 * m := by omega
    rw [h2m]
    exact hN₁ m (by omega)
  · rw [hm]
    exact hN₂ m (by omega)

end OMA.R_erdos_169_R2
