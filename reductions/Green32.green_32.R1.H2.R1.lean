import OMAReductions.R_Green32_green_32_R1

/-!
# Prime Residue Split (`p ≡ 1 mod 4` vs. `p ≡ 3 mod 4`) for `Green32.green_32.R1.H2`

For all sufficiently large primes `p ≥ 5`, `p` is odd so `p % 4 = 1` or `p % 4 = 3` (separating
primes where `-1` is a quadratic residue in `ℤ/p` from those where `-1` is a quadratic
non-residue).

Splits `Green32.green_32.R1.H2` cleanly into:
- `H1`: primes `p ≡ 1 (mod 4)`;
- `H2`: primes `p ≡ 3 (mod 4)`.
-/

namespace OMA.R_Green32_green_32_R1_H2_R1

open Filter
open scoped Pointwise

/-- Primes `p ≡ 1 (mod 4)` (`p ≥ 5`). -/
def H1 : Prop :=
  ∀ᶠ p in atTop, p.Prime → p % 4 = 1 → ∀ A : Finset (ZMod p), A.card = Nat.sqrt p →
    ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) (Nat.sqrt (10000 * p))

/-- Primes `p ≡ 3 (mod 4)` (`p ≥ 5`). -/
def H2 : Prop :=
  ∀ᶠ p in atTop, p.Prime → p % 4 = 3 → ∀ A : Finset (ZMod p), A.card = Nat.sqrt p →
    ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) (Nat.sqrt (10000 * p))

theorem main : H1 → H2 → OMA.R_Green32_green_32_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2, eventually_ge_atTop 5] with p hp1 hp2 hp5 hp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with hm1 | hm3
  · exact hp1 hp hm1
  · exact hp2 hp hm3

end OMA.R_Green32_green_32_R1_H2_R1
