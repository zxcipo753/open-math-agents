import OMAReductions.R_OpenQuantumProblem23_sicPOVMs_R1

/-!
# Dimension-Parity Split (`Even d` vs. `Odd d`) for Zauner Ghost Overlap Arrays (`OpenQuantumProblem23.sicPOVMs.R1.H1`)

Splits `OpenQuantumProblem23.sicPOVMs.R1.H1` (`4 ≤ d`) into even dimensions (`4 ≤ d`, `Even d`, `H1`)
and odd dimensions (`5 ≤ d`, `Odd d`, `H2`), separating the `2`-torsion parity behavior of
Weyl–Heisenberg phase factors `q i j = e (i^2 - i*j + j^2)` over `ZMod d`.
-/

open Matrix OpenQuantumProblem23
open scoped BigOperators

namespace OMA.R_OpenQuantumProblem23_sicPOVMs_R1_H1_R1

/-- Even-dimension Zauner ghost overlap array (`4 ≤ d`, `Even d`). -/
def H1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 4 ≤ d → Even d →
  let e := fun (t : ZMod d) => ZMod.stdAddChar t
  let q := fun (i j : ZMod d) => e (i^2 - i*j + j^2)
  let u : ℝ := ((d : ℝ) - 1 + Real.sqrt (((d : ℝ) - 1) ^ 2 - 4)) / 2
  ∃ (F : ZMod d → ZMod d → ℂ) (τ : ℂ →+* ℂ),
  F 0 0 = ((Real.sqrt u : ℂ) ^ 3) ∧
  (∀ i j, (i, j) ≠ (0, 0) → F i j * F (-i) (-j) = (q i j)⁻¹) ∧
  (∀ r s, (d : ℂ)⁻¹ * ∑ i, ∑ j, F i j * F (r-i) (s-j) * q i j * e (-i*r+j*(r-s)) =
      (Real.sqrt ((d : ℝ) - 3) : ℂ) * F r s + if (r,s) = (0,0) then (d : ℂ) else 0) ∧
  (∀ i j, (i,j) ≠ (0,0) → ‖τ (F i j)‖ = 1)

/-- Odd-dimension Zauner ghost overlap array (`5 ≤ d`, `Odd d`). -/
def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 5 ≤ d → Odd d →
  let e := fun (t : ZMod d) => ZMod.stdAddChar t
  let q := fun (i j : ZMod d) => e (i^2 - i*j + j^2)
  let u : ℝ := ((d : ℝ) - 1 + Real.sqrt (((d : ℝ) - 1) ^ 2 - 4)) / 2
  ∃ (F : ZMod d → ZMod d → ℂ) (τ : ℂ →+* ℂ),
  F 0 0 = ((Real.sqrt u : ℂ) ^ 3) ∧
  (∀ i j, (i, j) ≠ (0, 0) → F i j * F (-i) (-j) = (q i j)⁻¹) ∧
  (∀ r s, (d : ℂ)⁻¹ * ∑ i, ∑ j, F i j * F (r-i) (s-j) * q i j * e (-i*r+j*(r-s)) =
      (Real.sqrt ((d : ℝ) - 3) : ℂ) * F r s + if (r,s) = (0,0) then (d : ℂ) else 0) ∧
  (∀ i j, (i,j) ≠ (0,0) → ‖τ (F i j)‖ = 1)

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem23_sicPOVMs_R1.H1 := by
  intro h1 h2 d _ hd
  rcases Nat.even_or_odd d with hev | hodd
  · exact h1 d hd hev
  · obtain ⟨k, hk⟩ := hodd
    exact h2 d (by omega) ⟨k, hk⟩

end OMA.R_OpenQuantumProblem23_sicPOVMs_R1_H1_R1
