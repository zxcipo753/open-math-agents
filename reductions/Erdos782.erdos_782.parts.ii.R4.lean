import FormalConjectures.ErdosProblems.«782»

/-!
# Low-Dimension Proof (d = 0, 1) and Dimension Split of Erdos Problem 782 (Part ii)

Unconditionally proves the `d = 0` and `d = 1` Hilbert-cube-of-squares cases (`{0}` and `{0, 1}`)
and splits higher dimensions into `d = 2` (2D square Hilbert cubes) and `d ≥ 3`.
-/

namespace OMA.R_Erdos782_erdos_782_parts_ii_R4

open Erdos782

/-- Dimension `d = 2`: 2-dimensional Hilbert cubes inside the squares. -/
def H1 : Prop :=
  ∃ (a : ℤ) (b : Fin 2 → ℤ),
    (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}

/-- Higher dimensions `d ≥ 3`: `d`-dimensional Hilbert cubes inside the squares. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}

theorem main : H1 → H2 → type_of% @Erdos782.erdos_782.parts.ii := by
  intro h1 h2 d
  match d with
  | 0 =>
    refine ⟨(0 : ℤ), (fun _ : Fin 0 => (1 : ℤ)), (fun _ => one_ne_zero), ?_⟩
    intro x hx
    rcases hx with ⟨S, rfl⟩
    rw [Finset.eq_empty_of_isEmpty S]
    exact ⟨0, by norm_num⟩
  | 1 =>
    refine ⟨(0 : ℤ), (fun _ : Fin 1 => (1 : ℤ)), (fun _ => one_ne_zero), ?_⟩
    intro x hx
    rcases hx with ⟨S, rfl⟩
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by
        ext i
        rw [Fin.fin_one_eq_zero i]
        simp [h0]
      rw [hS]
      exact ⟨1, by norm_num⟩
    · have hS : S = ∅ := by
        ext i
        rw [Fin.fin_one_eq_zero i]
        simp [h0]
      rw [hS]
      exact ⟨0, by norm_num⟩
  | 2 => exact h1
  | n + 3 => exact h2 (n + 3) (by omega)

end OMA.R_Erdos782_erdos_782_parts_ii_R4
