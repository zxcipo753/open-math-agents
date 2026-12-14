import OMAStatements.S_arxiv_1908_03801

/-!
Reduction R2 for `arxiv-1908.03801`.

Splits finite-group word-measure automorphism rigidity in the free group `F_r` (`r ≥ 1`) into:
* `H1`: cyclic rank `r = 1`;
* `H2`: non-abelian free ranks `r ≥ 2`.
-/

namespace OMA.R_arxiv_1908_03801_R2

open OMA.S_arxiv_1908_03801

/-- Word-measure automorphism rigidity in `F_1` (`r = 1`). -/
def H1 : Prop :=
  ∀ w₁ w₂ : FreeGroup (Fin 1),
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin 1 → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin 1 → G // FreeGroup.lift x w₂ = g}) →
    ∃ φ : FreeGroup (Fin 1) ≃* FreeGroup (Fin 1), φ w₁ = w₂

/-- Word-measure automorphism rigidity in non-abelian free groups `F_r` (`2 ≤ r`). -/
def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
    ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_03801.main := by
  intro h1 h2 r hr w₁ w₂ heq
  by_cases hr1 : r = 1
  · subst hr1
    exact h1 w₁ w₂ heq
  · exact h2 r (by omega) w₁ w₂ heq

end OMA.R_arxiv_1908_03801_R2
