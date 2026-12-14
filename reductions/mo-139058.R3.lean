import OMAStatements.S_mo_139058

/-!
# Reduce mo-139058 by separating pairs containing 2 and ordered odd prime pairs

Splits eventual periodicity of the prime-pair iteration `f(p, q)` into pairs containing the even
prime `2` (`H1`), odd prime pairs with `p < q` (`H2`), and odd prime pairs with `q < p` (`H3`).
-/

namespace OMA.R_mo_139058_R3

open OMA.S_mo_139058

/-- Eventual periodicity when one of the starting primes is `2`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → (p = 2 ∨ q = 2) →
    ∃ i j : ℕ, i < j ∧ f^[i] (p, q) = f^[j] (p, q)

/-- Eventual periodicity for odd primes with `p < q`. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
    ∃ i j : ℕ, i < j ∧ f^[i] (p, q) = f^[j] (p, q)

/-- Eventual periodicity for odd primes with `q < p`. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
    ∃ i j : ℕ, i < j ∧ f^[i] (p, q) = f^[j] (p, q)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_139058.main := by
  intro h1 h2 h3 p q hp hq hne
  by_cases h2pq : p = 2 ∨ q = 2
  · exact h1 p q hp hq hne h2pq
  · push Not at h2pq
    have hop : Odd p := hp.odd_of_ne_two h2pq.1
    have hoq : Odd q := hq.odd_of_ne_two h2pq.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2 p q hp hq hop hoq hlt
    · exact h3 p q hp hq hop hoq hgt

end OMA.R_mo_139058_R3
