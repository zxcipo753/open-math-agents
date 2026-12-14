import OMAStatements.S_arxiv_2004_00035
import Mathlib

/-!
# Small-Pattern, Low-Girth, and High-Girth Regime Split (arxiv-2004.00035)

Decomposes the bipartite `K_{t,t}`-or-high-girth threshold function `f(t, k)` into
three structural regimes: trivial/edge patterns (`t ≤ 1`), low-girth bipartite bounds
(`2 ≤ t, k ≤ 4`), and the genuine high-girth regime (`2 ≤ t, 5 ≤ k`).
-/

namespace OMA.R_arxiv_2004_00035_R2

open OMA.S_arxiv_2004_00035

/-- Small-pattern regime `t ≤ 1`. -/
def H1 : Prop :=
  ∃ f₁ : ℕ → ℕ → ℕ, ∀ t k : ℕ, t ≤ 1 → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsBipartite → (f₁ t k : ℚ) ≤ avgDegree G →
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
        ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
          (k : ℕ∞) ≤ (G.induce s).egirth

/-- Low-girth regime `2 ≤ t` and `k ≤ 4`. -/
def H2 : Prop :=
  ∃ f₂ : ℕ → ℕ → ℕ, ∀ t k : ℕ, 2 ≤ t → k ≤ 4 → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsBipartite → (f₂ t k : ℚ) ≤ avgDegree G →
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
        ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
          (k : ℕ∞) ≤ (G.induce s).egirth

/-- High-girth regime `2 ≤ t` and `5 ≤ k`. -/
def H3 : Prop :=
  ∃ f₃ : ℕ → ℕ → ℕ, ∀ t k : ℕ, 2 ≤ t → 5 ≤ k → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsBipartite → (f₃ t k : ℚ) ≤ avgDegree G →
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
        ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
          (k : ℕ∞) ≤ (G.induce s).egirth

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2004_00035.main := by
  intro h1 h2 h3
  rcases h1 with ⟨f₁, hf1⟩
  rcases h2 with ⟨f₂, hf2⟩
  rcases h3 with ⟨f₃, hf3⟩
  refine ⟨fun t k => if t ≤ 1 then f₁ t k else if k ≤ 4 then f₂ t k else f₃ t k, ?_⟩
  intro t k V hfin G hbip hdeg
  by_cases ht : t ≤ 1
  · simp only [ht, ↓reduceIte] at hdeg
    exact hf1 t k ht V G hbip hdeg
  · by_cases hk : k ≤ 4
    · simp only [ht, hk, ↓reduceIte] at hdeg
      exact hf2 t k (by omega) hk V G hbip hdeg
    · simp only [ht, hk, ↓reduceIte] at hdeg
      exact hf3 t k (by omega) (by omega) V G hbip hdeg

end OMA.R_arxiv_2004_00035_R2
