import OMAStatements.S_arxiv_2108_02185

/-!
Reduction R1 for `arxiv-2108.02185`.

Splits convergence `equalityProbability n (min 1 (c / n)) → 1` by parity of `n`:
* `H1`: convergence along even `n = 2k`;
* `H2`: convergence along odd `n = 2k + 1`.
-/

namespace OMA.R_arxiv_2108_02185_R2

open Filter MeasureTheory Set OMA.S_arxiv_2108_02185

/-- Convergence of `equalityProbability` along even `n = 2k`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun k : ℕ => equalityProbability (2 * k) (min 1 (c / ((2 * k : ℕ) : ℝ))))
      atTop (nhds 1)

/-- Convergence of `equalityProbability` along odd `n = 2k + 1`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun k : ℕ => equalityProbability (2 * k + 1) (min 1 (c / ((2 * k + 1 : ℕ) : ℝ))))
      atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_02185.main := by
  intro h1 h2 c hc
  have hev := h1 c hc
  have hodd := h2 c hc
  rw [Filter.tendsto_def] at hev hodd ⊢
  intro s hs
  have h1s := hev s hs
  have h2s := hodd s hs
  rw [Filter.mem_atTop_sets] at h1s h2s ⊢
  obtain ⟨N₁, hN₁⟩ := h1s
  obtain ⟨N₂, hN₂⟩ := h2s
  refine ⟨2 * max N₁ N₂, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hke : n = 2 * k := by omega
    rw [hke]
    exact hN₁ k (by omega)
  · rw [hk]
    exact hN₂ k (by omega)

end OMA.R_arxiv_2108_02185_R2
