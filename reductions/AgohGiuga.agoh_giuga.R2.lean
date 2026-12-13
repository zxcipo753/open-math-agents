import FormalConjectures.Wikipedia.AgohGiuga

/-!
# `p = 2` Discharge and Necessity (von Staudt–Clausen) vs. Sufficiency Split for Agoh–Giuga (`R2`)

Unconditionally proves the `p = 2` case of `AgohGiugaCongr` (since `bernoulli' 1 = 1 / 2` gives
`2 * 1 + 2 = 1 * 2^2`), and splits `3 ≤ p` into:
- `H1`: prime necessity (classical von Staudt–Clausen direction),
- `H2`: congruence sufficiency (open Agoh–Giuga core).
-/

open AgohGiuga

namespace OMA.R_AgohGiuga_agoh_giuga_R2

/-- Prime necessity for `3 ≤ p` (von Staudt–Clausen direction). -/
def H1 : Prop :=
  ∀ p : ℕ, 3 ≤ p → p.Prime →
    ∃ (k : ℤ), let B := bernoulli' (p - 1); (p : ℤ) * B.num + (B.den : ℤ) = k * (p : ℤ) ^ 2

/-- Congruence sufficiency for `3 ≤ p` (open Agoh–Giuga core). -/
def H2 : Prop :=
  ∀ p : ℕ, 3 ≤ p →
    (∃ (k : ℤ), let B := bernoulli' (p - 1); (p : ℤ) * B.num + (B.den : ℤ) = k * (p : ℤ) ^ 2) →
    p.Prime

theorem main : H1 → H2 → type_of% @AgohGiuga.agoh_giuga := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨fun _ => ⟨1, ?_⟩, fun _ => Nat.prime_two⟩
    dsimp only
    rw [show (2 : ℕ) - 1 = 1 by rfl, bernoulli'_one]
    norm_num
  · exact ⟨h1 p (by omega), h2 p (by omega)⟩

end OMA.R_AgohGiuga_agoh_giuga_R2
