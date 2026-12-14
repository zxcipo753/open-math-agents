import FormalConjectures.Wikipedia.CarmichaelTotient

/-!
# Reduction for Carmichael's Totient Function Conjecture

We unconditionally discharge 75% of all positive integers (`n % 4 ≠ 0`):
* If `n` is odd, `m = 2 * n ≠ n` satisfies `φ (2 * n) = φ n`.
* If `n % 4 = 2`, writing `n = 2 * k` with `k` odd gives `m = k ≠ n` with `φ k = φ (2 * k) = φ n`.

Thus the conjecture reduces strictly to multiples of `4` (`n % 4 = 0`, `n ≥ 4`), split modulo `8`:
* `H1`: `n % 8 = 4`,
* `H2`: `n % 8 = 0`.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R3

open Nat

private lemma case_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    CarmichaelTotient.CarmichaelTotientFor n := by
  let k := n / 2
  have hne : k ≠ n := by omega
  have hodd : Odd k := ⟨n / 4, by omega⟩
  have hcop : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hodd
  have h2k : 2 * k = n := by omega
  refine ⟨k, hne, ?_⟩
  rw [← h2k, Nat.totient_mul hcop, Nat.totient_two, one_mul]

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 8 = 4 → CarmichaelTotient.CarmichaelTotientFor n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 8 = 0 → CarmichaelTotient.CarmichaelTotientFor n

theorem main : H1 → H2 → type_of% @CarmichaelTotient.charmichaelTotient := by
  intro h1 h2 n hn
  by_cases hodd : Odd n
  · exact CarmichaelTotient.carmichealTotientFor_odd hodd
  · have heven : n % 2 = 0 := by
      rw [Nat.not_odd_iff_even] at hodd
      obtain ⟨k, rfl⟩ := hodd
      omega
    by_cases hmod4 : n % 4 = 2
    · exact case_mod_four_eq_two hmod4
    · have hmod8 : n % 8 = 4 ∨ n % 8 = 0 := by omega
      rcases hmod8 with h4 | h0
      · exact h1 n hn h4
      · exact h2 n hn h0

end OMA.R_CarmichaelTotient_charmichaelTotient_R3
