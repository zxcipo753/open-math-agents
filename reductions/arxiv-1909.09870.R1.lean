import OMAStatements.S_arxiv_1909_09870

namespace OMA.R_arxiv_1909_09870_R1

open OMA.S_arxiv_1909_09870
open scoped BigOperators

def H1 : Prop :=
  ∀ (v e : ℕ) (source target : Fin e → Fin v),
    0 < v → v ≤ 8 * 1 + 8 →
    (∀ i, source i ≠ target i) →
    (∀ x, (Finset.univ.filter (fun i => source i = x)).card +
      (Finset.univ.filter (fun i => target i = x)).card = 3) →
    (∀ x y, Relation.ReflTransGen (adjacent source target none) x y) →
    (∀ i, Relation.ReflTransGen (adjacent source target (some i)) (source i) (target i)) →
    ¬ threeEdgeColourable source target →
    ∀ r : ℝ, hasCircularFlow source target r → 4 + 1 / (1 : ℝ) ≤ r

def H2 : Prop :=
  ∀ (k v e : ℕ) (source target : Fin e → Fin v),
    2 ≤ k → 0 < v → v ≤ 8 * k + 8 →
    (∀ i, source i ≠ target i) →
    (∀ x, (Finset.univ.filter (fun i => source i = x)).card +
      (Finset.univ.filter (fun i => target i = x)).card = 3) →
    (∀ x y, Relation.ReflTransGen (adjacent source target none) x y) →
    (∀ i, Relation.ReflTransGen (adjacent source target (some i)) (source i) (target i)) →
    ¬ threeEdgeColourable source target →
    ∀ r : ℝ, hasCircularFlow source target r → 4 + 1 / (k : ℝ) ≤ r

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_09870.main := by
  intro hk1 hk2 k v e source target hk hv hvb hloop hdeg hconn hbridge hcol r hflow
  by_cases h1 : k = 1
  · subst h1
    simpa using hk1 v e source target hv hvb hloop hdeg hconn hbridge hcol r hflow
  · exact hk2 k v e source target (by omega) hv hvb hloop hdeg hconn hbridge hcol r hflow

end OMA.R_arxiv_1909_09870_R1
