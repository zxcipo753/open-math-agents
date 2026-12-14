import FormalConjectures.Wikipedia.WallSunSun

/-!
# Companion-Matrix Trace Criterion in `ZMod (p^2)` for Wall–Sun–Sun Primes (`R2`)

Reduces the infinitude of Wall–Sun–Sun primes (`WallSunSun.infinite_isWallSunSunPrime`) to:
- `H1`: Arbitrarily large primes `p` for which the `p`-th power of the Fibonacci companion matrix
  `Q = !![1, 1; 1, 0]` over `ZMod (p^2)` has trace `1`.
- `H2`: Bridge from `Matrix.trace (Q ^ p) = 1` in `ZMod (p^2)` to `IsWallSunSunPrime p`.
-/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_R2

/-- Arbitrarily large primes `p` satisfying `Tr(Q^p) = 1` in `ZMod (p^2)`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p > N, p.Prime ∧
    Matrix.trace ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ^ p) = 1

/-- Any prime `p` with `Tr(Q^p) = 1` in `ZMod (p^2)` is a Wall–Sun–Sun prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    Matrix.trace ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) ^ p) = 1 →
    IsWallSunSunPrime p

theorem main : H1 → H2 → type_of% @WallSunSun.infinite_isWallSunSunPrime := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  rcases h1 N with ⟨p, hpN, hp, htr⟩
  exact ⟨p, h2 p hp htr, hpN⟩

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_R2
