import OMAStatements.S_arxiv_1907_05379

/-!
Reduction R1 for `arxiv-1907.05379`.

Splits the asymptotic limit `expectedLongest p₀ p₁ p₂ n / n^(1/3) → 3` by parity of `n`:
* `H1`: convergence along even sample sizes `n = 2k`;
* `H2`: convergence along odd sample sizes `n = 2k + 1`.
-/

namespace OMA.R_arxiv_1907_05379_R1

open MeasureTheory Filter OMA.S_arxiv_1907_05379

/-- Limit `expectedLongest / (2k)^(1/3) → 3` along even `n = 2k`. -/
def H1 : Prop :=
  ∀ p₀ p₁ p₂ : ℝ × ℝ, AffineIndependent ℝ ![p₀, p₁, p₂] →
    Tendsto (fun k : ℕ => expectedLongest p₀ p₁ p₂ (2 * k) / ((2 * k : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
      atTop (nhds 3)

/-- Limit `expectedLongest / (2k + 1)^(1/3) → 3` along odd `n = 2k + 1`. -/
def H2 : Prop :=
  ∀ p₀ p₁ p₂ : ℝ × ℝ, AffineIndependent ℝ ![p₀, p₁, p₂] →
    Tendsto (fun k : ℕ =>
      expectedLongest p₀ p₁ p₂ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
      atTop (nhds 3)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_05379.main := by
  intro h1 h2 p₀ p₁ p₂ haff
  have hev := h1 p₀ p₁ p₂ haff
  have hodd := h2 p₀ p₁ p₂ haff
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

end OMA.R_arxiv_1907_05379_R1
