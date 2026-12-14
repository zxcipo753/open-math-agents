import OMAStatements.S_arxiv_2110_12482


/-!
Reduction R2 for `arxiv-2110.12482`.
-/

namespace OMA.R_arxiv_2110_12482_R2

open OMA.S_arxiv_2110_12482
open MeasureTheory
open scoped BigOperators ENNReal

def H1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∀ (U : Fin (d + 1) → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d (d + 1) p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ g : Fin (d + 1) → Point d → ℂ,
            (∀ j, MemLp (g j) p (volume.restrict (U j))) →
            eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / (d + 1 : ℕ)) volume ≤
              C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

def H2 : Prop :=
  ∀ (d k : ℕ), 2 ≤ k → k ≤ d →
    ∀ (U : Fin k → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d k p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ g : Fin k → Point d → ℂ,
            (∀ j, MemLp (g j) p (volume.restrict (U j))) →
            eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k) volume ≤
              C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_12482.main := by
  intro htop hsub d k hk hkd U hU htr p q hp hq hr
  by_cases h : k = d + 1
  · subst h
    exact htop d (by omega) U hU htr p q hp hq hr
  · exact hsub d k hk (by omega) U hU htr p q hp hq hr

end OMA.R_arxiv_2110_12482_R2
