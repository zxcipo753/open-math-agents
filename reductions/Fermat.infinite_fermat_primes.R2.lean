import FormalConjectures.Wikipedia.Fermat

/-!
# Pepin-Test Reduction for Infinitely Many Fermat Primes (`Fermat.infinite_fermat_primes.R2`)

Reduces `Fermat.infinite_fermat_primes` to:
- `H1`: sufficiency direction of Pepin's primality test (`F_n ∣ 3 ^ (2 ^ (2 ^ n - 1)) + 1` implies
  `F_n` is prime for `n ≥ 1`),
- `H2`: unbounded existence of indices `n ≥ 1` passing Pepin's congruence test.
-/

namespace OMA.R_Fermat_infinite_fermat_primes_R2

/-- Sufficiency of Pepin's primality test for Fermat numbers `F_n` (`n ≥ 1`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (3 ^ (2 ^ (2 ^ n - 1)) + 1) % n.fermatNumber = 0 → Prime n.fermatNumber

/-- Arbitrarily large indices `n ≥ 1` satisfy Pepin's congruence test. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, max 1 (N + 1) ≤ n ∧ (3 ^ (2 ^ (2 ^ n - 1)) + 1) % n.fermatNumber = 0

theorem main : H1 → H2 → type_of% @Fermat.infinite_fermat_primes := by
  intro h1 h2
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hpep⟩ := h2 N
  exact ⟨n, h1 n (by omega) hpep, by omega⟩

end OMA.R_Fermat_infinite_fermat_primes_R2
