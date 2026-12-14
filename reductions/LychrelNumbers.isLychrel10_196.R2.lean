import FormalConjectures.Wikipedia.LychrelNumbers

/-!
# Reduction for `196` Being a Base-10 Lychrel Number

We unconditionally verify and discharge the first `10` iterations `k < 10` of the
reverse-and-add orbit starting at `196` by finite computation.
The remaining steps `k ≥ 10` are split by parity into even (`H1`) and odd (`H2`) iteration counts.
-/

namespace OMA.R_LychrelNumbers_isLychrel10_196_R2

private lemma small_iters_not_palindrome {k : ℕ} (hk : k < 10) :
    ¬ LychrelNumbers.IsPalindrome10 (LychrelNumbers.lychrelStep^[k] 196) := by
  interval_cases k <;> (dsimp [LychrelNumbers.IsPalindrome10]; decide)

def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → Even k →
    ¬ LychrelNumbers.IsPalindrome10 (LychrelNumbers.lychrelStep^[k] 196)

def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k → Odd k →
    ¬ LychrelNumbers.IsPalindrome10 (LychrelNumbers.lychrelStep^[k] 196)

theorem main : H1 → H2 → type_of% @LychrelNumbers.isLychrel10_196 := by
  intro h1 h2 k
  by_cases hk : k < 10
  · exact small_iters_not_palindrome hk
  · have hk10 : 10 ≤ k := by omega
    rcases Nat.even_or_odd k with hev | hodd
    · exact h1 k hk10 hev
    · exact h2 k hk10 hodd

end OMA.R_LychrelNumbers_isLychrel10_196_R2
