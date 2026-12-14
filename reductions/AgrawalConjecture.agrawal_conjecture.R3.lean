import FormalConjectures.Wikipedia.Agrawal

/-!
# Unconditional `r ≤ 2` Discharge and Even/Odd `n` Split for Agrawal's Conjecture (`R3`)

Unconditionally discharges the small-degree cases `r = 1` and `r = 2`:
- For `r = 1`, `ZMod 1` is subsingleton, so `(n^2 : ZMod 1) = 1`.
- For `r = 2`, `n.gcd 2 = 1` forces `n` odd, so `(n : ZMod 2) = 1` and `(n^2 : ZMod 2) = 1`.

Splits the remaining `3 ≤ r` regime into even `n` (`H1`) and odd `n` (`H2`).
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R3

open Polynomial

/-- Even-`n` regime (`3 ≤ r`) of Agrawal's conjecture. -/
def H1 : Prop :=
  ∀ (n r : ℕ), n > 1 → 3 ≤ r → n.gcd r = 1 → Even n →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod n))^r - 1} : Set (Polynomial (ZMod n))))
        ((Polynomial.X - 1)^n) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod n))^r - 1} : Set (Polynomial (ZMod n))))
        (Polynomial.X^n - 1) →
    (n.Prime ∨ (n^2 : ZMod r) = 1)

/-- Odd-`n` regime (`3 ≤ r`) of Agrawal's conjecture. -/
def H2 : Prop :=
  ∀ (n r : ℕ), n > 1 → 3 ≤ r → n.gcd r = 1 → Odd n →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod n))^r - 1} : Set (Polynomial (ZMod n))))
        ((Polynomial.X - 1)^n) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod n))^r - 1} : Set (Polynomial (ZMod n))))
        (Polynomial.X^n - 1) →
    (n.Prime ∨ (n^2 : ZMod r) = 1)

theorem main : H1 → H2 → type_of% @AgrawalConjecture.agrawal_conjecture := by
  intro h1 h2 n r hn hr hgcd
  dsimp only
  intro hcong
  by_cases hr1 : r = 1
  · subst hr1
    exact Or.inr (Subsingleton.elim _ _)
  · by_cases hr2 : r = 2
    · subst hr2
      right
      have hodd : n % 2 = 1 := by
        have hnot2 : ¬ 2 ∣ n := by
          intro h2n
          have h2g : 2 ∣ n.gcd 2 := Nat.dvd_gcd h2n (dvd_refl 2)
          rw [hgcd] at h2g
          omega
        omega
      have hn1 : (n : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod n 2, hodd]
        rfl
      rw [hn1, one_pow]
    · have hr3 : 3 ≤ r := by omega
      rcases Nat.even_or_odd n with hev | hodd
      · exact h1 n r hn hr3 hgcd hev hcong
      · exact h2 n r hn hr3 hgcd hodd hcong

end OMA.R_AgrawalConjecture_agrawal_conjecture_R3
