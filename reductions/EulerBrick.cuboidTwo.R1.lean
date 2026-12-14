import FormalConjectures.Wikipedia.EulerBrick

/-!
# Coprime Parity Split (`Odd/Odd` vs. Opposite Parity) for `EulerBrick.cuboidTwo`

Since `Nat.Coprime a b` rules out `Even a ∧ Even b`, splits the Second Cuboid Conjecture
`EulerBrick.cuboidTwo` cleanly into two disjoint 2-adic parity regimes:
- `H1`: both parameters odd (`Odd a ∧ Odd b`);
- `H2`: parameters of opposite parity (`(Even a ∧ Odd b) ∨ (Odd a ∧ Even b)`).
-/

namespace OMA.R_EulerBrick_cuboidTwo_R1

open EulerBrick

/-- Second Cuboid Conjecture for coprime odd pairs `(a, b)` (`Odd a ∧ Odd b`). -/
def H1 : Prop :=
  ∀ ⦃a b : ℕ⦄, a.Coprime b → 0 < a → 0 < b → a ≠ b → Odd a → Odd b → CuboidTwoFor a b

/-- Second Cuboid Conjecture for coprime pairs `(a, b)` of opposite parity. -/
def H2 : Prop :=
  ∀ ⦃a b : ℕ⦄, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)) → CuboidTwoFor a b

theorem main : H1 → H2 → type_of% @EulerBrick.cuboidTwo := by
  intro hodd hopp a b hcop ha hb hne
  rcases Nat.even_or_odd a with hea | hoa <;> rcases Nat.even_or_odd b with heb | hob
  · exfalso
    have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd hea.two_dvd heb.two_dvd
    rw [hcop.gcd_eq_one] at h2
    exact absurd h2 (by decide)
  · exact hopp hcop ha hb hne (Or.inl ⟨hea, hob⟩)
  · exact hopp hcop ha hb hne (Or.inr ⟨hoa, heb⟩)
  · exact hodd hcop ha hb hne hoa hob

end OMA.R_EulerBrick_cuboidTwo_R1
