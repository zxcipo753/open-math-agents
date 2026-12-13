import OMAStatements.S_wp_are_there_any_wall_sun_sun_primes

/-!
# Legendre-Symbol Fibonacci Divisibility Reduction for Wall–Sun–Sun Primes (`wp-are-there-any-wall-sun-sun-primes.R1`)

Reduces `wp-are-there-any-wall-sun-sun-primes` (`∃ p, IsWallSunSunPrime p`) via the classical
Wall (1960) / Sun–Sun (1992) characterization:
- `H1`: for every prime `p ∉ {2, 5}`, `p^2 ∣ F_{p - (5/p)}` implies `IsWallSunSunPrime p`,
- `H2`: there exists a prime `p ∉ {2, 5}` with `p^2 ∣ F_{p - (5/p)}`.
-/

open OMA.S_wp_are_there_any_wall_sun_sun_primes

namespace OMA.R_wp_are_there_any_wall_sun_sun_primes_R1

/-- Wall–Sun–Sun characterization: for `p.Prime` with `p ≠ 2, 5`, divisibility `p^2 ∣ F_{p - (5/p)}`
implies `IsWallSunSunPrime p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
    (p % 5 = 1 ∨ p % 5 = 4 → p ^ 2 ∣ Nat.fib (p - 1)) →
    (p % 5 = 2 ∨ p % 5 = 3 → p ^ 2 ∣ Nat.fib (p + 1)) →
    IsWallSunSunPrime p

/-- Existence of a prime `p ≠ 2, 5` satisfying `p^2 ∣ F_{p - (5/p)}`. -/
def H2 : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p % 5 = 1 ∨ p % 5 = 4 → p ^ 2 ∣ Nat.fib (p - 1)) ∧
    (p % 5 = 2 ∨ p % 5 = 3 → p ^ 2 ∣ Nat.fib (p + 1))

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_any_wall_sun_sun_primes.main := by
  rintro h1 ⟨p, hp, h2, h5, ha, hb⟩
  exact ⟨p, h1 p hp h2 h5 ha hb⟩

end OMA.R_wp_are_there_any_wall_sun_sun_primes_R1
