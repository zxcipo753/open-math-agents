import OMAStatements.S_arxiv_2101_09718

/-!
Reduction R1 for `arxiv-2101.09718`.

Splits the asymptotic limit `count k / (10 * log k) → 1` by parity of `k`:
* `H1`: convergence along even `k = 2m`;
* `H2`: convergence along odd `k = 2m + 1`.
-/

namespace OMA.R_arxiv_2101_09718_R2

open Filter Topology OMA.S_arxiv_2101_09718

/-- Asymptotic limit along even indices `2m`. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ => (count (2 * m) : ℝ) / (10 * Real.log (2 * m : ℕ))) atTop (𝓝 1)

/-- Asymptotic limit along odd indices `2m + 1`. -/
def H2 : Prop :=
  Tendsto (fun m : ℕ => (count (2 * m + 1) : ℝ) / (10 * Real.log (2 * m + 1 : ℕ))) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_09718.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Filter.tendsto_def] at h1 h2 ⊢
  intro s hs
  have h1s := h1 s hs
  have h2s := h2 s hs
  rw [Filter.mem_atTop_sets] at h1s h2s ⊢
  obtain ⟨N₁, hN₁⟩ := h1s
  obtain ⟨N₂, hN₂⟩ := h2s
  refine ⟨2 * max N₁ N₂, fun k hk => ?_⟩
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hke : k = 2 * m := by omega
    rw [hke]
    exact hN₁ m (by omega)
  · rw [hm]
    exact hN₂ m (by omega)

end OMA.R_arxiv_2101_09718_R2
