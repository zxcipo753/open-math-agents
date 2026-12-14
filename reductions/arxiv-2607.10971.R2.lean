import OMAStatements.S_arxiv_2607_10971
import Mathlib

/-!
# Omega-Lower and O-Upper Decomposition of Heisenberg Discrepancy Exponent (arxiv-2607.10971)

Decomposes `IsGLB {κ | AdmissibleExponent q κ} (2*q - 1)` for `q ≥ 3` into the lower-bound
(Omega) theorem showing every admissible exponent satisfies `2*q - 1 ≤ κ` (`H1`) and the
upper-bound (O) theorem showing `2*q - 1 + ε` is admissible for every `ε > 0` (`H2`).
-/

namespace OMA.R_arxiv_2607_10971_R2

open OMA.S_arxiv_2607_10971

/-- Lower bound (Omega-result): every admissible exponent satisfies `2*q - 1 ≤ κ`. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ κ : ℝ, AdmissibleExponent q κ → 2 * (q : ℝ) - 1 ≤ κ

/-- Upper bound (O-result): every exponent strictly above `2*q - 1` is admissible. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ ε : ℝ, 0 < ε → AdmissibleExponent q (2 * (q : ℝ) - 1 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_10971.main := by
  intro h1 h2 q hq
  refine ⟨fun κ hκ => h1 q hq κ hκ, fun b hb => ?_⟩
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  exact hb (h2 q hq ε hε)

end OMA.R_arxiv_2607_10971_R2
