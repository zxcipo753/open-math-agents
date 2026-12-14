import OMAStatements.S_arxiv_1812_04117
import Mathlib

/-!
# Minkowski-Sum Symmetry and Cardinality-Order Split of arxiv-1812.04117

Proves commutativity `Set.image2 (· + ·) A B = Set.image2 (· + ·) B A` in `main` to reduce
the planar triangulation Brunn-Minkowski inequality to `A.ncard ≤ B.ncard`, split into
equal cardinality (`A.ncard = B.ncard`) and strictly smaller cardinality (`A.ncard < B.ncard`).
-/

namespace OMA.R_arxiv_1812_04117_R2

open OMA.S_arxiv_1812_04117

/-- Equal-cardinality planar point sets (`A.ncard = B.ncard`). -/
def H1 : Prop :=
  ∀ A B : Set (ℝ × ℝ), A.Finite → B.Finite → A.ncard = B.ncard →
    ¬ Collinear ℝ A → ¬ Collinear ℝ B →
    Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (Set.image2 (· + ·) A B))

/-- Strictly ordered-cardinality planar point sets (`A.ncard < B.ncard`). -/
def H2 : Prop :=
  ∀ A B : Set (ℝ × ℝ), A.Finite → B.Finite → A.ncard < B.ncard →
    ¬ Collinear ℝ A → ¬ Collinear ℝ B →
    Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (Set.image2 (· + ·) A B))

private lemma image2_add_comm (A B : Set (ℝ × ℝ)) :
    Set.image2 (· + ·) A B = Set.image2 (· + ·) B A := by
  ext z
  simp only [Set.mem_image2]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, add_comm b a⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, ha, b, hb, add_comm a b⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1812_04117.main := by
  intro h1 h2 A B hA hB hncA hncB
  rcases lt_trichotomy A.ncard B.ncard with hlt | heq | hgt
  · exact h2 A B hA hB hlt hncA hncB
  · exact h1 A B hA hB heq hncA hncB
  · rw [add_comm (Real.sqrt (tr A)) (Real.sqrt (tr B)), image2_add_comm A B]
    exact h2 B A hB hA hgt hncB hncA

end OMA.R_arxiv_1812_04117_R2
