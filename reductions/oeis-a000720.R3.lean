import OMAStatements.S_oeis_a000720

/-!
Reduction R3 for `oeis-a000720`.

Splits the second Hardy-Littlewood conjecture `π(x + y) ≤ π(x) + π(y)` by parity of `x`:
* `H1`: even `x ≥ 2` and `y ≥ 2`;
* `H2`: odd `x ≥ 3` and `y ≥ 2`.
-/

namespace OMA.R_oeis_a000720_R3

open OMA.S_oeis_a000720

/-- Subadditivity of `Nat.primeCounting` for even `x ≥ 2` and `y ≥ 2`. -/
def H1 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → Even x →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Subadditivity of `Nat.primeCounting` for odd `x ≥ 3` and `y ≥ 2`. -/
def H2 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → Odd x →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000720.main := by
  intro h1 h2 x y hx hy
  rcases Nat.even_or_odd x with hev | hodd
  · exact h1 x y hx hy hev
  · exact h2 x y hx hy hodd

end OMA.R_oeis_a000720_R3
