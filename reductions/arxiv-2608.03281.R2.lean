import OMAStatements.S_arxiv_2608_03281
import Mathlib

/-!
# Ordering, Corner-Removal, and Symmetry-Uniqueness Split for LR Maximizers (arxiv-2608.03281)

Separates the three structural claims about Littlewood-Richardson maximizer triples:
nested ordering `a ≤ b ≤ c` (`H1`), the corner-removal condition `RemovesOnlyCorners a b`
(`H2`), and uniqueness up to symmetry for `n ≥ 28` (`H3`).
-/

namespace OMA.R_arxiv_2608_03281_R2

open OMA.S_arxiv_2608_03281

/-- Nested ordering `a ≤ b ≤ c` for Littlewood-Richardson maximizers (`16 ≤ n`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c → a ≤ b ∧ b ≤ c

/-- Corner-removal property `RemovesOnlyCorners a b` for maximizers (`16 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (a b c : YoungDiagram), 16 ≤ n → IsMaximizer n a b c → RemovesOnlyCorners a b

/-- Uniqueness up to symmetry for maximizers (`28 ≤ n`). -/
def H3 : Prop :=
  ∀ (n : ℕ) (a b c a' b' c' : YoungDiagram), 28 ≤ n →
    IsMaximizer n a b c → IsMaximizer n a' b' c' →
    SameUpToSymmetry a b c a' b' c'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2608_03281.main := by
  intro h1 h2 h3
  refine ⟨fun n a b c hn hmax => ?_, h3⟩
  rcases h1 n a b c hn hmax with ⟨hab, hbc⟩
  exact ⟨hab, hbc, h2 n a b c hn hmax⟩

end OMA.R_arxiv_2608_03281_R2
