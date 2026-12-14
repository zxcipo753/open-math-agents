import OMAStatements.S_arxiv_1906_07058

/-!
Reduction R2 for `arxiv-1906.07058`.

Separates the two geometric assertions for parabolic graphs of irreducible FC-type Coxeter groups:
* `H1`: unbounded diameter (`∀ N, ∃ p q, N < edist p q`);
* `H2`: four-point Gromov hyperbolicity (`FourPointHyperbolic (parabolicGraph M)`).
-/

namespace OMA.R_arxiv_1906_07058_R2

open OMA.S_arxiv_1906_07058

/-- Infinite diameter of the parabolic graph of an irreducible FC-type Coxeter matrix. -/
def H1 : Prop :=
  ∀ (S : Type) [Finite S] [Nontrivial S] (M : CoxeterMatrix S),
    Irreducible M → IsFC M →
      ∀ N : ℕ, ∃ p q : Vertex M, (N : ℕ∞) < (parabolicGraph M).edist p q

/-- Gromov four-point hyperbolicity of the parabolic graph. -/
def H2 : Prop :=
  ∀ (S : Type) [Finite S] [Nontrivial S] (M : CoxeterMatrix S),
    Irreducible M → IsFC M →
      FourPointHyperbolic (parabolicGraph M)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_07058.main := by
  intro h1 h2 S _ _ M hirr hfc
  exact ⟨h1 S M hirr hfc, h2 S M hirr hfc⟩

end OMA.R_arxiv_1906_07058_R2
