import OMAStatements.S_arxiv_2108_10953

/-!
Reduction R1 for `arxiv-2108.10953`.

Splits the full-density limit for twists with height bound `ε` by parity of the height bound `B`:
* `H1`: convergence along even `B = 2k`;
* `H2`: convergence along odd `B = 2k + 1`.
-/

namespace OMA.R_arxiv_2108_10953_R1

open Filter OMA.S_arxiv_2108_10953

/-- Full-density limit along even bounds `B = 2k`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k : ℕ => ((boundedTwists (2 * k) ∩ {d | HasHeightBound d ε}).ncard : ℝ) /
      ((boundedTwists (2 * k)).ncard : ℝ)) atTop (nhds 1)

/-- Full-density limit along odd bounds `B = 2k + 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k : ℕ => ((boundedTwists (2 * k + 1) ∩ {d | HasHeightBound d ε}).ncard : ℝ) /
      ((boundedTwists (2 * k + 1)).ncard : ℝ)) atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_10953.main := by
  intro h1 h2 ε hε
  have hev := h1 ε hε
  have hodd := h2 ε hε
  rw [Filter.tendsto_def] at hev hodd ⊢
  intro s hs
  have h1s := hev s hs
  have h2s := hodd s hs
  rw [Filter.mem_atTop_sets] at h1s h2s ⊢
  obtain ⟨N₁, hN₁⟩ := h1s
  obtain ⟨N₂, hN₂⟩ := h2s
  refine ⟨2 * max N₁ N₂, fun B hB => ?_⟩
  rcases Nat.even_or_odd B with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hBe : B = 2 * k := by omega
    rw [hBe]
    exact hN₁ k (by omega)
  · rw [hk]
    exact hN₂ k (by omega)

end OMA.R_arxiv_2108_10953_R1
