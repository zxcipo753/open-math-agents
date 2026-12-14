import OMAStatements.S_arxiv_2210_06768
import Mathlib

/-!
# Denominator-Parity Decomposition for Irrationality of the Euler-Gompertz Constant (arxiv-2210.06768)

Reduces `Irrational eulerGompertz` to ruling out reduced rational representations `p / q`
with even positive denominator (`H1`) and with odd positive denominator (`H2`).
-/

namespace OMA.R_arxiv_2210_06768_R2

open OMA.S_arxiv_2210_06768

/-- `eulerGompertz` is not a reduced rational `p / q` with even positive denominator `q`. -/
def H1 : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → Even q → p.natAbs.Coprime q → eulerGompertz ≠ (p : ℝ) / (q : ℝ)

/-- `eulerGompertz` is not a reduced rational `p / q` with odd positive denominator `q`. -/
def H2 : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → Odd q → p.natAbs.Coprime q → eulerGompertz ≠ (p : ℝ) / (q : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_06768.main := by
  intro h1 h2
  rintro ⟨r, hr⟩
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    rw [Rat.cast_def]
  have heq : eulerGompertz = (r.num : ℝ) / (r.den : ℝ) := hr.symm.trans hcast
  rcases Nat.even_or_odd r.den with he | ho
  · exact h1 r.num r.den r.den_pos he r.reduced heq
  · exact h2 r.num r.den r.den_pos ho r.reduced heq

end OMA.R_arxiv_2210_06768_R2
