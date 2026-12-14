import OMAStatements.S_arxiv_2401_11152

namespace OMA.R_arxiv_2401_11152_R2

open OMA.S_arxiv_2401_11152

/-- Vertex-count upper bound for closed 2-dimensional triangulations. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ T : ClosedTriangulation 2 n,
      (∀ a b, Relation.EqvGen T.dualStep a b) →
      T.HasNoFaceReversal →
      (∀ v, T.HasPLSphereLink v) →
      2 * Nat.card T.vertexClasses ≤ n + 4

/-- Vertex-count upper bound for closed even-dimensional triangulations of dimension d >= 4. -/
def H2 : Prop :=
  ∀ d n : ℕ, 4 ≤ d → Even d → 0 < n →
    ∀ T : ClosedTriangulation d n,
      (∀ a b, Relation.EqvGen T.dualStep a b) →
      T.HasNoFaceReversal →
      (∀ v, T.HasPLSphereLink v) →
      2 * Nat.card T.vertexClasses ≤ n + 2 * d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2401_11152.main := by
  intro h1 h2 d n hd hdeven hn T hconn hno hlink
  by_cases hd2 : d = 2
  · subst hd2
    exact h1 n hn T hconn hno hlink
  · have hd4 : 4 ≤ d := by
      rcases hdeven with ⟨k, hk⟩
      omega
    exact h2 d n hd4 hdeven hn T hconn hno hlink

end OMA.R_arxiv_2401_11152_R2
