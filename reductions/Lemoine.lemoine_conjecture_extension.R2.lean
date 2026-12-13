import FormalConjectures.Wikipedia.Lemoine

/-!
# Residue-Mod-4 Split (`n % 4 = 1` vs. `n % 4 = 3`) for Lemoine's Conjecture Extension (`R2`)

Splits odd integers `n > 8` in `Lemoine.lemoine_conjecture_extension` into `n % 4 = 1` (`H1`)
and `n % 4 = 3` (`H2`).
-/

open Lemoine

namespace OMA.R_Lemoine_lemoine_conjecture_extension_R2

/-- Extended Lemoine conjecture for `n > 8` with `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n % 4 = 1 →
    ∃ (p q r s a b : ℕ), OddPrime p ∧ OddPrime q ∧ OddPrime r ∧ OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

/-- Extended Lemoine conjecture for `n > 8` with `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → n % 4 = 3 →
    ∃ (p q r s a b : ℕ), OddPrime p ∧ OddPrime q ∧ OddPrime r ∧ OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

theorem main : H1 → H2 → type_of% @Lemoine.lemoine_conjecture_extension := by
  intro h1 h2 n hn hodd
  obtain ⟨k, hk⟩ := hodd
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod4 with hm1 | hm3
  · exact h1 n hn hm1
  · exact h2 n hn hm3

end OMA.R_Lemoine_lemoine_conjecture_extension_R2
