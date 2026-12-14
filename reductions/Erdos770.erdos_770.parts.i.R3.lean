import FormalConjectures.ErdosProblems.«770»

/-!
# Small Primes and Mod-4 Prime Split of Erdos Problem 770 (Part i)

Splits existence of the asymptotic density of `{n | h n = p}` across primes `p` into
small primes (`p ≤ 3`), Pythagorean primes (`p ≡ 1 [MOD 4]`), and non-Pythagorean odd
primes (`p ≡ 3 [MOD 4]`, `p ≥ 5`).
-/

namespace OMA.R_Erdos770_erdos_770_parts_i_R3

open Set Erdos770

/-- Small primes `p = 2` and `p = 3`. -/
def H1 : Prop :=
  (∃ a, HasDensity {n | h n = 2} a) ∧ (∃ a, HasDensity {n | h n = 3} a)

/-- Primes `p ≡ 1 [MOD 4]`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ a, HasDensity {n | h n = p} a

/-- Primes `p ≥ 5` with `p ≡ 3 [MOD 4]`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 4 = 3 → ∃ a, HasDensity {n | h n = p} a

theorem main : H1 → H2 → H3 → type_of% @Erdos770.erdos_770.parts.i := by
  intro h1 h2 h3 p hp
  by_cases hp2 : p = 2
  · subst hp2; exact h1.1
  · by_cases hp3 : p = 3
    · subst hp3; exact h1.2
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      have hge5 : 5 ≤ p := by
        have hgt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
        rcases hodd with ⟨k, rfl⟩
        omega
      rcases hodd with ⟨k, rfl⟩
      by_cases hk : k % 2 = 0
      · exact h2 (2 * k + 1) hp (by omega)
      · exact h3 (2 * k + 1) hp hge5 (by omega)

end OMA.R_Erdos770_erdos_770_parts_i_R3
