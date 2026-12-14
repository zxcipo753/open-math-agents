import OMAStatements.S_arxiv_2401_11152

namespace OMA.R_arxiv_2401_11152_R1

open OMA.S_arxiv_2401_11152

def H1 : Prop :=
  ∀ d n : ℕ, 0 < d → d % 4 = 0 → 0 < n →
    ∀ T : ClosedTriangulation d n,
      (∀ a b, Relation.EqvGen T.dualStep a b) →
      T.HasNoFaceReversal →
      (∀ v, T.HasPLSphereLink v) →
      2 * Nat.card T.vertexClasses ≤ n + 2 * d

def H2 : Prop :=
  ∀ d n : ℕ, 0 < d → d % 4 = 2 → 0 < n →
    ∀ T : ClosedTriangulation d n,
      (∀ a b, Relation.EqvGen T.dualStep a b) →
      T.HasNoFaceReversal →
      (∀ v, T.HasPLSphereLink v) →
      2 * Nat.card T.vertexClasses ≤ n + 2 * d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2401_11152.main := by
  intro h0 h2 d n hd hev hn T hconn hrev hlink
  by_cases h : d % 4 = 0
  · exact h0 d n hd h hn T hconn hrev hlink
  · rcases hev with ⟨m, hm⟩
    exact h2 d n hd (by omega) hn T hconn hrev hlink

end OMA.R_arxiv_2401_11152_R1
