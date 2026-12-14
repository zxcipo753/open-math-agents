import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1

/-! A factorization criterion for pairs with a common deficient part. -/

namespace OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1

/-- Seek two prime cofactors by factoring the square of the common part.
The third prime is then fixed by the first two. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ m p q : ℕ, N ≤ m ∧ 0 < m ∧ p.Prime ∧ q.Prime ∧ p < q ∧
    ¬ p ∣ m ∧ ¬ q ∣ m ∧ (p*q+p+q).Prime ∧ ¬ (p*q+p+q) ∣ m ∧
    let s : ℤ := ↑(∑ d ∈ m.properDivisors, d)
    s < m ∧ (((m : ℤ) - s) * p - s) * (((m : ℤ) - s) * q - s) = (m : ℤ)^2

/-- Adjoining a fresh prime multiplies the full divisor sum by one plus that prime. -/
def H2 : Prop :=
  ∀ m p : ℕ, 0 < m → p.Prime → ¬ p ∣ m →
    (∑ d ∈ (m*p).properDivisors, d) + m*p =
      ((∑ d ∈ m.properDivisors, d) + m) * (p+1)

lemma balance (m s p q : ℤ) (hs : s < m)
    (hf : ((m-s)*p-s)*((m-s)*q-s) = m^2) :
    (s+m)*(p+1)*(q+1) = m*p*q + m*(p*q+p+q) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs.ne')
  linear_combination -hf

theorem main : H1 → H2 → OMA.R_AmicableNumbers_infinitely_many_amicable_R1.H2 := by
  intro factors extend N
  obtain ⟨m,p,q,hN,hm,hp,hq,lt,pm,qm,hr,rm,hs,hf⟩ := factors N
  let r := p*q+p+q
  have rp : 0 < r := hr.pos
  have pp := hp.pos
  have qp := hq.pos
  have fresh : ¬ q ∣ m*p := by
    intro h
    exact lt.not_ge (Nat.le_of_dvd pp ((hq.dvd_mul.mp h).resolve_left qm))
  have key : ((∑ d ∈ m.properDivisors, d) + m) * (p+1) * (q+1) =
      m*p*q + m*r := by
    unfold r
    exact_mod_cast balance m (↑(∑ d ∈ m.properDivisors, d)) p q hs hf
  have a := extend (m*p) q (by positivity) hq fresh
  rw [extend m p hm hp pm, key] at a
  have b := extend m r hm hr rm
  rw [show r + 1 = (p+1)*(q+1) by unfold r; ring, ← mul_assoc, key] at b
  have eq : (∑ d ∈ (m*p*q).properDivisors, d) = m*r := by omega
  have ge := (Nat.le_mul_of_pos_right m pp).trans (Nat.le_mul_of_pos_right _ qp)
  refine ⟨m*p*q, hN.trans ge, hm.trans_le ge, ?_, ?_⟩
  · rw [eq, mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left (show p*q < r by unfold r; omega) hm).ne
  · rw [eq]
    omega

end OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1
