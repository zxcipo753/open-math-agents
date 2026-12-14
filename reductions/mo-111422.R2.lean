import OMAStatements.S_mo_111422

/-!
# Reduce mo-111422 by discharging primes p ≤ 5 and splitting odd primes modulo 4

Unconditionally verifies that `2` is not a `p`-th power modulo `2^p - 1` for `p ∈ {2, 3, 5}`,
and splits all primes `p ≥ 7` into `p ≡ 1 (mod 4)` (`H1`) and `p ≡ 3 (mod 4)` (`H2`).
-/

namespace OMA.R_mo_111422_R2

/-- Non-existence of `p`-th roots of `2` modulo `2^p - 1` for primes `p ≥ 7` with `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 → ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2

/-- Non-existence of `p`-th roots of `2` modulo `2^p - 1` for primes `p ≥ 7` with `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2

private lemma case_p2 : ∀ x : ZMod (2 ^ 2 - 1), x ^ 2 ≠ 2 := by
  change ∀ x : ZMod 3, x ^ 2 ≠ 2
  decide
private lemma case_p3 : ∀ x : ZMod (2 ^ 3 - 1), x ^ 3 ≠ 2 := by
  change ∀ x : ZMod 7, x ^ 3 ≠ 2
  decide
private lemma case_p5 : ∀ x : ZMod (2 ^ 5 - 1), x ^ 5 ≠ 2 := by
  change ∀ x : ZMod 31, x ^ 5 ≠ 2
  decide

theorem main : H1 → H2 → type_of% @OMA.S_mo_111422.main := by
  intro h1 h2 p hp x
  by_cases hlt : p < 7
  · interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact case_p2 x
    · exact case_p3 x
    · exact absurd hp (by decide)
    · exact case_p5 x
    · exact absurd hp (by decide)
  · have hp7 : 7 ≤ p := by omega
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with hm1 | hm3
    · exact h1 p hp hp7 hm1 x
    · exact h2 p hp hp7 hm3 x

end OMA.R_mo_111422_R2
