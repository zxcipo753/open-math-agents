import FormalConjectures.Wikipedia.ClassNumberProblem

/-!
# Prime-Discriminant (`p ≡ 1 (mod 4)`) Norm-Criterion Reduction for the Real Quadratic Class Number One Problem (`R2`)

Unconditionally proves that every prime `p : ℕ` yields a squarefree integer `(p : ℤ) > 1` and
that `Nat.cast : ℕ → ℤ` preserves infinitude. Reduces `ClassNumberProblem.class_number_problem`
to prime discriminants `p ≡ 1 (mod 4)`:
- `H1`: sufficiency of the Minkowski norm-equation criterion `x^2 - p * y^2 = ± 4 * q` for
  split/ramified primes `q` with `4 * q^2 ≤ p`,
- `H2`: infinitude of primes `p ≡ 1 (mod 4)` satisfying this elementary norm criterion.
-/

namespace OMA.R_ClassNumberProblem_class_number_problem_R2

open ClassNumberProblem

/-- Sufficiency of the elementary norm criterion for prime discriminants `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    (∀ q : ℕ, q.Prime → 4 * q ^ 2 ≤ p →
      (∃ t : ℤ, (q : ℤ) ∣ t ^ 2 - t - ((p : ℤ) - 1) / 4) →
      ∃ x y : ℤ, x ^ 2 - (p : ℤ) * y ^ 2 = 4 * (q : ℤ) ∨
        x ^ 2 - (p : ℤ) * y ^ 2 = -4 * (q : ℤ)) →
    IsClassNumberOne (p : ℤ)

/-- Infinitude of primes `p ≡ 1 (mod 4)` satisfying the elementary norm criterion. -/
def H2 : Prop :=
  { p : ℕ | p.Prime ∧ p % 4 = 1 ∧
    ∀ q : ℕ, q.Prime → 4 * q ^ 2 ≤ p →
      (∃ t : ℤ, (q : ℤ) ∣ t ^ 2 - t - ((p : ℤ) - 1) / 4) →
      ∃ x y : ℤ, x ^ 2 - (p : ℤ) * y ^ 2 = 4 * (q : ℤ) ∨
        x ^ 2 - (p : ℤ) * y ^ 2 = -4 * (q : ℤ) }.Infinite

theorem main : H1 → H2 → type_of% @ClassNumberProblem.class_number_problem := by
  intro h1 h2
  have himg : (((↑) : ℕ → ℤ) ''
      { p : ℕ | p.Prime ∧ p % 4 = 1 ∧
        ∀ q : ℕ, q.Prime → 4 * q ^ 2 ≤ p →
          (∃ t : ℤ, (q : ℤ) ∣ t ^ 2 - t - ((p : ℤ) - 1) / 4) →
          ∃ x y : ℤ, x ^ 2 - (p : ℤ) * y ^ 2 = 4 * (q : ℤ) ∨
            x ^ 2 - (p : ℤ) * y ^ 2 = -4 * (q : ℤ) }).Infinite :=
    h2.image (Set.injOn_of_injective Nat.cast_injective)
  refine himg.mono ?_
  rintro d ⟨p, ⟨hp, hmod, hcrit⟩, rfl⟩
  refine ⟨?_, ?_, h1 p hp hmod hcrit⟩
  · exact Int.squarefree_natCast.mpr hp.squarefree
  · exact_mod_cast hp.one_lt

end OMA.R_ClassNumberProblem_class_number_problem_R2
