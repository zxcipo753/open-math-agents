import OMAStatements.S_mo_146589

/-!
# Reduce mo-146589 by separating even, odd prime-power, and odd multi-prime composite counterexamples

Splits the primality criterion `n > 9 ∧ n φ(n) ≡ 2 (mod σ(n)) → n.Prime` into ruling out even
integers `n > 9` (`H1`), odd composite prime powers `n > 9` (`H2`), and odd composite integers
`n > 9` with at least two distinct prime factors (`H3`).
-/

namespace OMA.R_mo_146589_R3

/-- No even integer `n > 9` satisfies `n φ(n) ≡ 2 (mod σ(n))`. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → Even n → ¬ (n * Nat.totient n ≡ 2 [MOD ArithmeticFunction.sigma 1 n])

/-- No odd composite prime power `n > 9` satisfies `n φ(n) ≡ 2 (mod σ(n))`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → Odd n → ¬ n.Prime → IsPrimePow n →
    ¬ (n * Nat.totient n ≡ 2 [MOD ArithmeticFunction.sigma 1 n])

/-- No odd non-prime-power composite `n > 9` satisfies `n φ(n) ≡ 2 (mod σ(n))`. -/
def H3 : Prop :=
  ∀ n : ℕ, 9 < n → Odd n → ¬ n.Prime → ¬ IsPrimePow n →
    ¬ (n * Nat.totient n ≡ 2 [MOD ArithmeticFunction.sigma 1 n])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_146589.main := by
  intro h1 h2 h3 n hn hcong
  by_contra hnp
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hn hev hcong
  · by_cases hpp : IsPrimePow n
    · exact h2 n hn hodd hnp hpp hcong
    · exact h3 n hn hodd hnp hpp hcong

end OMA.R_mo_146589_R3
