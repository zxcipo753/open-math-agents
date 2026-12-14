import OMAStatements.S_mo_141953

/-!
# Reduce mo-141953 by eliminating p = p', using symmetry to order p < p', and splitting prime vs higher-power exponents

Unconditionally rules out `p = p'` (since `p ∣ p^(2b) + 1` is impossible for a prime `p` and
`b > 0`), uses symmetry between `(p, a)` and `(p', b)` to assume `p < p'`, and splits into
`a = 1 ∧ b = 1` (`H1`) versus `2 ≤ a ∨ 2 ≤ b` (`H2`).
-/

namespace OMA.R_mo_141953_R2

private theorem not_dvd_pow_sq_add_one {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    ¬ p ∣ (p ^ b) ^ 2 + 1 := by
  intro hdvd
  have hpow : p ∣ (p ^ b) ^ 2 := dvd_pow (dvd_pow_self p (Nat.ne_of_gt hb)) (by decide)
  have h1 : p ∣ 1 := (Nat.dvd_add_right hpow).mp hdvd
  exact hp.not_dvd_one h1

/-- Ordered prime case `p < p'` with `a = 1` and `b = 1`. -/
def H1 : Prop :=
  ∀ p p' : ℕ, p.Prime → p'.Prime → p % 4 = 1 → p' % 4 = 1 → p < p' →
    p ∣ p' ^ 2 + 1 → p' ∣ p ^ 2 + 1 →
      ¬ ((p ^ 2 - 1).primeFactors = (p' ^ 2 - 1).primeFactors ∧
        insert p (p ^ 2 + 1).primeFactors = insert p' (p' ^ 2 + 1).primeFactors)

/-- Ordered higher-exponent case `p < p'` with `2 ≤ a ∨ 2 ≤ b`. -/
def H2 : Prop :=
  ∀ p p' a b : ℕ, p.Prime → p'.Prime → p % 4 = 1 → p' % 4 = 1 → p < p' →
    0 < a → 0 < b → (2 ≤ a ∨ 2 ≤ b) →
    let q := p ^ a
    let q' := p' ^ b
    p ∣ q' ^ 2 + 1 → p' ∣ q ^ 2 + 1 →
      ¬ ((q ^ 2 - 1).primeFactors = (q' ^ 2 - 1).primeFactors ∧
        insert p (q ^ 2 + 1).primeFactors = insert p' (q' ^ 2 + 1).primeFactors)

theorem main : H1 → H2 → type_of% @OMA.S_mo_141953.main := by
  intro h1 h2 p p' a b hp hp' hm hm' ha hb q q' hdiv1 hdiv2 heq
  dsimp only [q, q'] at hdiv1 hdiv2 heq
  rcases lt_trichotomy p p' with hlt | rfl | hgt
  · by_cases h11 : a = 1 ∧ b = 1
    · rcases h11 with ⟨rfl, rfl⟩
      exact h1 p p' hp hp' hm hm' hlt (by simpa using hdiv1) (by simpa using hdiv2) (by simpa using heq)
    · exact h2 p p' a b hp hp' hm hm' hlt ha hb (by omega) hdiv1 hdiv2 heq
  · exact not_dvd_pow_sq_add_one hp hb hdiv1
  · have heq' : ((p' ^ b) ^ 2 - 1).primeFactors = ((p ^ a) ^ 2 - 1).primeFactors ∧
        insert p' ((p' ^ b) ^ 2 + 1).primeFactors = insert p ((p ^ a) ^ 2 + 1).primeFactors :=
      ⟨heq.1.symm, heq.2.symm⟩
    by_cases h11 : b = 1 ∧ a = 1
    · rcases h11 with ⟨rfl, rfl⟩
      exact h1 p' p hp' hp hm' hm hgt (by simpa using hdiv2) (by simpa using hdiv1) (by simpa using heq')
    · exact h2 p' p b a hp' hp hm' hm hgt hb ha (by omega) hdiv2 hdiv1 heq'

end OMA.R_mo_141953_R2
