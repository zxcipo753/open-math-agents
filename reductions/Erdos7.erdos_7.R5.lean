import FormalConjectures.ErdosProblems.«7»

/-!
# Explicit Integer-Modulus Odd Covering System Reduction for Erdős Problem 7 (`R5`)

Decouples the ideal-theoretic `StrictCoveringSystem ℤ` interface from elementary modular arithmetic:
- `H1`: Bridge from a finite family of pairwise distinct odd integers `m : Fin k → ℕ` (`3 ≤ m i`)
  and residues `a : Fin k → ℤ` covering `ℤ` to a `StrictCoveringSystem ℤ` with odd nontrivial
  moduli.
- `H2`: Existence of a finite distinct odd-modulus (`≥ 3`) covering system of `ℤ`.
-/

namespace OMA.R_Erdos7_erdos_7_R5

/-- Bridge from explicit odd distinct integer moduli covering `ℤ` to `StrictCoveringSystem ℤ`. -/
def H1 : Prop :=
  (∃ (k : ℕ) (m : Fin k → ℕ) (a : Fin k → ℤ),
    Function.Injective m ∧
    (∀ i, 3 ≤ m i ∧ Odd (m i)) ∧
    ∀ z : ℤ, ∃ i, (m i : ℤ) ∣ z - a i) →
  ∃ (C : StrictCoveringSystem ℤ), ∀ i,
    ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤

/-- Existence of a finite distinct odd-modulus (`≥ 3`) covering system of `ℤ`. -/
def H2 : Prop :=
  ∃ (k : ℕ) (m : Fin k → ℕ) (a : Fin k → ℤ),
    Function.Injective m ∧
    (∀ i, 3 ≤ m i ∧ Odd (m i)) ∧
    ∀ z : ℤ, ∃ i, (m i : ℤ) ∣ z - a i

theorem main : H1 → H2 → type_of% @Erdos7.erdos_7 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos7_erdos_7_R5
