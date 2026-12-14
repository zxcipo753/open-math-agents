import FormalConjectures.ErdosProblems.«364»

/-!
# Unconditional Mod-4 Congruence (`n ≡ 3 (mod 4)`) and Mod-8 Split for Erdős Problem 364 (`R3`)

Unconditionally proves that any consecutive triple `(n, n + 1, n + 2)` of powerful numbers must
satisfy `n % 4 = 3` (otherwise one of `n`, `n + 1`, `n + 2` is congruent to `2 (mod 4)`, which
cannot be powerful by `not_full_of_prime_mod_prime_sq`).

Splits `n % 4 = 3` cleanly modulo `8`:
- `H1`: no consecutive powerful triple with `n % 8 = 3` (`n + 1 ≡ 4 (mod 8)`),
- `H2`: no consecutive powerful triple with `n % 8 = 7` (`8 ∣ n + 1`).
-/

namespace OMA.R_Erdos364_erdos_364_R3

open Nat

/-- No consecutive powerful triple with `n ≡ 3 (mod 8)`. -/
def H1 : Prop :=
  ¬ ∃ n : ℕ, n % 8 = 3 ∧ Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)

/-- No consecutive powerful triple with `n ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ¬ ∃ n : ℕ, n % 8 = 7 ∧ Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)

theorem main : H1 → H2 → type_of% @Erdos364.erdos_364 := by
  intro h1 h2
  rintro ⟨n, hn0, hn1, hn2⟩
  have hnot2 : ∀ m : ℕ, Powerful m → m % 4 ≠ 2 := by
    intro m hm hmod
    have hnot : ¬ Powerful m := by
      have := not_full_of_prime_mod_prime_sq m 1 Nat.prime_two
      simpa [hmod] using this
    exact hnot hm
  have h0 : n % 4 ≠ 2 := hnot2 n hn0
  have h1' : (n + 1) % 4 ≠ 2 := hnot2 (n + 1) hn1
  have h2' : (n + 2) % 4 ≠ 2 := hnot2 (n + 2) hn2
  have hmod8 : n % 8 = 3 ∨ n % 8 = 7 := by omega
  rcases hmod8 with h3 | h7
  · exact h1 ⟨n, h3, hn0, hn1, hn2⟩
  · exact h2 ⟨n, h7, hn0, hn1, hn2⟩

end OMA.R_Erdos364_erdos_364_R3
