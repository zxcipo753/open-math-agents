import OMAStatements.S_mo_100612

/-!
# Reduce mo-100612 by discharging dimension 0 and separating low and high dimensions

Discharges dimension `n = 0` unconditionally (since `U` is a nonempty subset of a subsingleton
Euclidean space) and splits positive dimensions into low dimensions `1 ≤ n ≤ 3` (`H1`) and
high dimensions `4 ≤ n` (`H2`).
-/

namespace OMA.R_mo_100612_R2

/-- Low-dimensional regime `1 ≤ n ≤ 3` for contractible open sets with a unique-minimum level-connected function. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 3 → ∀ (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
    ContractibleSpace U →
    ∀ f : U → ℝ, Continuous f →
      (∃! x : U, ∀ y : U, f x ≤ f y) →
      (∀ t ∈ Set.range f, IsPathConnected (f ⁻¹' ({t} : Set ℝ))) →
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

/-- High-dimensional regime `4 ≤ n` for contractible open sets with a unique-minimum level-connected function. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
    ContractibleSpace U →
    ∀ f : U → ℝ, Continuous f →
      (∃! x : U, ∀ y : U, f x ≤ f y) →
      (∀ t ∈ Set.range f, IsPathConnected (f ⁻¹' ({t} : Set ℝ))) →
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

theorem main : H1 → H2 → type_of% @OMA.S_mo_100612.main := by
  intro h1 h2 n U hopen hcontr f hcont hmin hconn
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨x0, _, _⟩ := hmin
    exact ⟨{
      toFun := fun x => x.val
      invFun := fun _ => x0
      left_inv := fun x => Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun y => Subsingleton.elim _ _
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_const }⟩
  · by_cases hn3 : n ≤ 3
    · exact h1 n (by omega) hn3 U hopen hcontr f hcont hmin hconn
    · exact h2 n (by omega) U hopen hcontr f hcont hmin hconn

end OMA.R_mo_100612_R2
