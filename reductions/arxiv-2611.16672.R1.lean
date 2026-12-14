import OMAStatements.S_arxiv_2611_16672
import Mathlib

namespace OMA.R_arxiv_2611_16672_R1

open FirstOrder Set OMA.S_arxiv_2611_16672
open scoped ContDiff

/-- Compact strong triangulation without an auxiliary map in dimensions `1 ≤ n ≤ 3`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))),
    1 ≤ n → n ≤ 3 → CompactInput A (fun S : E => S.val) →
    CompactTriangulation A (fun S : E => S.val) (fun _ => (0 : Space 0))

/-- Compact strong triangulation compatible with a continuous restricted-analytic auxiliary map
in dimensions `1 ≤ n ≤ 2`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))) (f : A → Space m),
    1 ≤ n → n ≤ 2 → CompactInput A (fun S : E => S.val) →
    Continuous f → DefinableGraph false univ f →
    CompactTriangulation A (fun S : E => S.val) f

/-- Locally compact strong triangulation without an auxiliary map in dimensions `1 ≤ n ≤ 3`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))),
    1 ≤ n → n ≤ 3 → LocalInput A (fun S : E => S.val) (fun _ => (0 : Space 0)) →
    LocalTriangulation A (fun S : E => S.val) (fun _ => (0 : Space 0))

/-- Locally compact strong triangulation compatible with a locally definable continuous
auxiliary map in dimensions `1 ≤ n ≤ 2`. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (A : Set (Space n)) (E : Set (Set (Space n))) (f : A → Space m),
    1 ≤ n → n ≤ 2 → LocalInput A (fun S : E => S.val) f →
    LocalTriangulation A (fun S : E => S.val) f

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_16672.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_arxiv_2611_16672_R1
