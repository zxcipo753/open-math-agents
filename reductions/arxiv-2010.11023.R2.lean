import OMAStatements.S_arxiv_2010_11023
import Mathlib

/-!
# Construction and Lower-Bound Split of Grid Edge-Resolving Dimension (arxiv-2010.11023)

Splits the exact minimum resolving-set characterization `IsLeast ... (predictedDimension e f)`
into constructing a resolving set of size `predictedDimension e f` (upper bound) and proving
that every resolving set has cardinality at least `predictedDimension e f` (lower bound).
-/

namespace OMA.R_arxiv_2010_11023_R2

open OMA.S_arxiv_2010_11023

/-- Upper bound: existence of a resolving set `S` of cardinality `predictedDimension e f`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
    ∀ e f : Vertex m n, 2 ≤ gridDistance e f →
      ∃ S : Finset (Vertex m n), S.card = predictedDimension e f ∧ Resolves e f S

/-- Lower bound: every resolving set `S` has cardinality at least `predictedDimension e f`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
    ∀ e f : Vertex m n, 2 ≤ gridDistance e f →
      ∀ S : Finset (Vertex m n), Resolves e f S → predictedDimension e f ≤ S.card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_11023.main := by
  intro h1 h2 m n hm hn e f hdist
  refine ⟨h1 m n hm hn e f hdist, ?_⟩
  rintro k ⟨S, rfl, hres⟩
  exact h2 m n hm hn e f hdist S hres

end OMA.R_arxiv_2010_11023_R2
