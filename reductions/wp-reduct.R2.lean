import OMAStatements.S_wp_reduct

/-!
# Empty-Signature Discharge (`m = 0`) and Single-Relation (`m = 1`) vs. Multi-Relation (`2 ≤ m`) Split for Thomas's Reduct Conjecture (`R2`)

Unconditionally proves `m = 0` (every permutation of `ℕ` is an automorphism of an empty-signature
structure, so `⊤` is the unique closed supergroup), and splits `1 ≤ m` into single-relation
structures (`m = 1`, `H1`) and multi-relation structures (`2 ≤ m`, `H2`).
-/

open OMA.S_wp_reduct

namespace OMA.R_wp_reduct_R2

/-- Single-relation homogeneous finitely bounded structures (`m = 1`). -/
def H1 : Prop :=
  ∀ (ar : Fin 1 → ℕ) (M : Str 1 ar ℕ), Homogeneous M → FinitelyBounded M →
    {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut M σ → σ ∈ H}.Finite

/-- Multi-relation homogeneous finitely bounded structures (`2 ≤ m`). -/
def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (ar : Fin m → ℕ) (M : Str m ar ℕ), Homogeneous M → FinitelyBounded M →
    {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut M σ → σ ∈ H}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_wp_reduct.main := by
  intro h1 h2 m ar M hhom hfb
  by_cases hm0 : m = 0
  · subst hm0
    refine (Set.finite_singleton (⊤ : Subgroup (Equiv.Perm ℕ))).subset ?_
    intro H hH
    rw [Set.mem_singleton_iff]
    ext σ
    simp only [Subgroup.mem_top, iff_true]
    exact hH.2 σ ⟨σ.injective, fun i => Fin.elim0 i⟩
  · by_cases hm1 : m = 1
    · subst hm1
      exact h1 ar M hhom hfb
    · exact h2 m (by omega) ar M hhom hfb

end OMA.R_wp_reduct_R2
