import FormalConjectures.Wikipedia.Superperfectnumbers

/-!
# Reduction for Nonexistence of `(2, 5)`-Perfect Numbers

We unconditionally discharge small candidates `n < 20` by direct computation and split
`n ≥ 20` by parity into:
* `H1`: even `(2, 5)`-perfect numbers `n ≥ 20`,
* `H2`: odd `(2, 5)`-perfect numbers `n ≥ 20`.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R2

private lemma no_small {n : ℕ} (hn : n < 20) : ¬ Nat.IsPerfectFor n 2 5 := by
  unfold Nat.IsPerfectFor
  interval_cases n <;> decide

def H1 : Prop :=
  ¬ ∃ n : ℕ, 20 ≤ n ∧ Even n ∧ Nat.IsPerfectFor n 2 5

def H2 : Prop :=
  ¬ ∃ n : ℕ, 20 ≤ n ∧ Odd n ∧ Nat.IsPerfectFor n 2 5

theorem main : H1 → H2 → type_of% @Superperfect.twoFivePerfect := by
  intro h1 h2 ⟨n, hn⟩
  by_cases hlt : n < 20
  · exact no_small hlt hn
  · have h20 : 20 ≤ n := by omega
    rcases Nat.even_or_odd n with hev | hodd
    · exact h1 ⟨n, h20, hev, hn⟩
    · exact h2 ⟨n, h20, hodd, hn⟩

end OMA.R_Superperfect_twoFivePerfect_R2
