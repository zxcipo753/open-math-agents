import OMAStatements.S_arxiv_2001_03289

/-!
Reduction R1 for `arxiv-2001.03289`.

Splits Monsky-type odd congruent dissection of the unit square into convex polygons by `n mod 4`:
* `H1`: odd `n ≥ 3` with `n % 4 = 1`;
* `H2`: odd `n ≥ 3` with `n % 4 = 3`.
-/

namespace OMA.R_arxiv_2001_03289_R1

open OMA.S_arxiv_2001_03289

/-- Congruent convex polygon dissection of the unit square for `n % 4 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 4 = 1 → ∀ P : Set E, IsConvexPolygon P →
    (∃ f : Fin n → (E ≃ᵢ E),
      (⋃ i, (f i) '' P) = box 1 1 ∧
      ∀ i j, i ≠ j → Disjoint (interior ((f i) '' P)) (interior ((f j) '' P))) →
    IsRectangle P

/-- Congruent convex polygon dissection of the unit square for `n % 4 = 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 4 = 3 → ∀ P : Set E, IsConvexPolygon P →
    (∃ f : Fin n → (E ≃ᵢ E),
      (⋃ i, (f i) '' P) = box 1 1 ∧
      ∀ i j, i ≠ j → Disjoint (interior ((f i) '' P)) (interior ((f j) '' P))) →
    IsRectangle P

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_03289.main := by
  intro h1 h2 n hodd hn P hpoly hdis
  rcases hodd with ⟨m, hm⟩
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod with h1m | h3m
  · exact h1 n hn h1m P hpoly hdis
  · exact h2 n hn h3m P hpoly hdis

end OMA.R_arxiv_2001_03289_R1
