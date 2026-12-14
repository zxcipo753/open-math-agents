import OMAStatements.S_arxiv_2610_01216
import Mathlib

/-!
# Even-vs-Odd Order Split of Regular Morley Reflection-Free Shape Matrices (arxiv-2610.01216)

Splits existence of a reflection-free regular Morley shape matrix of order `n ≥ 6` into
even orders `n ≥ 6` and odd orders `n ≥ 7`.
-/

namespace OMA.R_arxiv_2610_01216_R3

open OMA.S_arxiv_2610_01216

/-- Even orders `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K

/-- Odd orders `n ≥ 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n → ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_01216.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hn hev
  · exact h2 n (by obtain ⟨r, hr⟩ := hodd; omega) hodd

end OMA.R_arxiv_2610_01216_R3
