import OMAStatements.S_arxiv_1908_03801

/-!
# Reduction for arXiv:1908.03801

We split the profinite/finite-group word-distribution orbit conjecture on `FreeGroup (Fin r)`
at the abelian/non-abelian boundary:
* `H1`: rank `r = 1` (cyclic free group `ℤ`),
* `H2`: ranks `2 ≤ r` (non-abelian free groups).
-/

namespace OMA.R_arxiv_1908_03801_R3

def H1 : Prop :=
  ∀ w₁ w₂ : FreeGroup (Fin 1),
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin 1 → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin 1 → G // FreeGroup.lift x w₂ = g}) →
    ∃ φ : FreeGroup (Fin 1) ≃* FreeGroup (Fin 1), φ w₁ = w₂

def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
        Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
    ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_03801.main := by
  intro h1 h2 r hr w₁ w₂ hdist
  by_cases hr1 : r = 1
  · subst hr1
    exact h1 w₁ w₂ hdist
  · exact h2 r (by omega) w₁ w₂ hdist

end OMA.R_arxiv_1908_03801_R3
