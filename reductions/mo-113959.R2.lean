import OMAStatements.S_mo_113959

/-!
# Reduce mo-113959 by discharging primes and splitting even and odd composite starting values

Unconditionally discharges prime starting values `n` (via `k = 0`) and splits composite integers
`n ≥ 2` into even composites (`H1`) and odd composites (`H2`).
-/

namespace OMA.R_mo_113959_R2

open OMA.S_mo_113959

/-- Every even composite integer `n ≥ 4` reaches a prime under iteration of `f`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → Even n → ∃ k : ℕ, (f^[k] n).Prime

/-- Every odd composite integer `n ≥ 9` reaches a prime under iteration of `f`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → Odd n → ∃ k : ℕ, (f^[k] n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_113959.main := by
  intro h1 h2 n hn
  by_cases hp : n.Prime
  · exact ⟨0, hp⟩
  · rcases Nat.even_or_odd n with hev | hodd
    · exact h1 n hn hp hev
    · exact h2 n hn hp hodd

end OMA.R_mo_113959_R2
