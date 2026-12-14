import OMAStatements.S_arxiv_2509_13432

namespace OMA.R_arxiv_2509_13432_R5

open OMA.S_arxiv_2509_13432

/-- Sharply transitive 1-factorization conjecture for even-order 2-regular vertex-transitive digraphs. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
    (∀ x y, Relation.ReflTransGen edge x y) →
    vertexTransitive edge →
    (∀ v, {u | edge v u}.ncard = 2) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, edge v (F i v)) ∧
      (∀ v u, edge v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)),
        [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

/-- Sharply transitive 1-factorization conjecture for odd-order 2-regular vertex-transitive digraphs. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
    (∀ x y, Relation.ReflTransGen edge x y) →
    vertexTransitive edge →
    (∀ v, {u | edge v u}.ncard = 2) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, edge v (F i v)) ∧
      (∀ v u, edge v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)),
        [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_13432.main := by
  intro h1 h2 n hn edge hloop hconn hvt hdeg
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he edge hloop hconn hvt hdeg
  · exact h2 n hn ho edge hloop hconn hvt hdeg

end OMA.R_arxiv_2509_13432_R5
