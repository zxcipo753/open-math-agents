import OMAStatements.S_arxiv_2611_33646

namespace OMA.R_arxiv_2611_33646_R1

open OMA.S_arxiv_2611_33646
open Manifold Bundle MeasureTheory Filter
open scoped Manifold ContDiff BigOperators Bundle ENNReal Topology

def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    25 ≤ n → n ≤ 29 →
    (∃ g : SmoothMetric n M, ∀ p, 0 < scalar (chartMetric g p) (chartAt (Model n) p p)) →
    ∀ (p : M) (l : ℕ), 6 ≤ l →
      ∃ (g : SmoothMetric n M) (u : ℕ → M → ℝ),
        (∀ j < l, VanishesAt g j p) ∧
        (∀ q : M, ¬ VanishesAt g l q) ∧
        (∀ k, YamabeSolution g (u k)) ∧
        (∃ q : ℕ → M, Tendsto q atTop (𝓝 p) ∧ Tendsto (fun k => u k (q k)) atTop atTop) ∧
        (∀ k, conformalVolume g (u k) < roundVolume n) ∧
        Tendsto (fun k => conformalVolume g (u k)) atTop (𝓝 (roundVolume n))

def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    30 ≤ n → n ≤ 51 →
    (∃ g : SmoothMetric n M, ∀ p, 0 < scalar (chartMetric g p) (chartAt (Model n) p p)) →
    ∀ (p : M) (l : ℕ), 4 ≤ l →
      ∃ (g : SmoothMetric n M) (u : ℕ → M → ℝ),
        (∀ j < l, VanishesAt g j p) ∧
        (∀ q : M, ¬ VanishesAt g l q) ∧
        (∀ k, YamabeSolution g (u k)) ∧
        (∃ q : ℕ → M, Tendsto q atTop (𝓝 p) ∧ Tendsto (fun k => u k (q k)) atTop atTop) ∧
        (∀ k, conformalVolume g (u k) < roundVolume n) ∧
        Tendsto (fun k => conformalVolume g (u k)) atTop (𝓝 (roundVolume n))

def H3 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    52 ≤ n →
    (∃ g : SmoothMetric n M, ∀ p, 0 < scalar (chartMetric g p) (chartAt (Model n) p p)) →
    ∀ (p : M) (l : ℕ), 2 ≤ l →
      ∃ (g : SmoothMetric n M) (u : ℕ → M → ℝ),
        (∀ j < l, VanishesAt g j p) ∧
        (∀ q : M, ¬ VanishesAt g l q) ∧
        (∀ k, YamabeSolution g (u k)) ∧
        (∃ q : ℕ → M, Tendsto q atTop (𝓝 p) ∧ Tendsto (fun k => u k (q k)) atTop atTop) ∧
        (∀ k, conformalVolume g (u k) < roundVolume n) ∧
        Tendsto (fun k => conformalVolume g (u k)) atTop (𝓝 (roundVolume n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_33646.main := by
  intro h1 h2 h3 n M _ _ _ _ _ _ hn hpos p l hl
  by_cases h29 : n ≤ 29
  · simp only [h29, ↓reduceIte] at hl
    exact h1 n M hn h29 hpos p l hl
  · by_cases h51 : n ≤ 51
    · simp only [h29, h51, ↓reduceIte] at hl
      exact h2 n M (by omega) h51 hpos p l hl
    · simp only [h29, h51, ↓reduceIte] at hl
      exact h3 n M (by omega) hpos p l hl

end OMA.R_arxiv_2611_33646_R1
