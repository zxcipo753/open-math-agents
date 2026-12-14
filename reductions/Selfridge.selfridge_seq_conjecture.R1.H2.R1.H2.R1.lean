import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1
import Mathlib

/-! A partial factorization and a cube-root sieve for the remaining cofactor. -/

namespace OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1_H2_R1

/-- Remove a divisor supported on at most five primes. It suffices to
sieve the cofactor through its cube root, without factoring it. -/
def H1 : Prop :=
  ∃ n d m : ℕ, 13 ≤ n ∧ 2 ^ (2 ^ n) + 1 = d * m ∧
    d.primeFactors.card ≤ 5 ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p ^ 3

/-- The congruence restriction on prime divisors. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ n) + 1 → 2 ^ (n + 2) ∣ p - 1

lemma residual (m : ℕ) (hm : 0 < m)
    (sieve : ∀ p : ℕ, p.Prime → p ∣ m → m < p ^ 3) :
    m.primeFactors.card ≤ 2 := by
  by_contra! many
  have ne : m ≠ 1 := by
    intro h
    simp [h] at many
  have prime := Nat.minFac_prime ne
  apply (sieve _ prime (Nat.minFac_dvd m)).not_ge
  calc
    m.minFac ^ 3 ≤ m.minFac ^ m.primeFactors.card :=
      Nat.pow_le_pow_right prime.pos many
    _ = ∏ _p ∈ m.primeFactors, m.minFac := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun _ hp => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        (Nat.dvd_of_mem_primeFactors hp))
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H2 := by
  classical
  intro partialFactors congruence
  obtain ⟨n, d, m, hn, eq, hd, sieve⟩ := partialFactors
  let N : ℕ := 2 ^ (2 ^ n) + 1
  have pos : 0 < N := Nat.succ_pos _
  have mul : 0 < d * m := eq ▸ (show 0 < 2 ^ (2 ^ n) + 1 from pos)
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at mul)
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at mul)
  have size : Fintype.card (↥N.primeFactors) ≤ 7 := by
    rw [Fintype.card_coe, show N = d * m from eq, Nat.primeFactors_mul dp.ne' mp.ne']
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hd (residual m mp sieve))
  let e : ↥N.primeFactors ↪ Fin 7 :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb size)
  let ps := Function.extend e (fun p => p.val) (fun _ => 2)
  let es := Function.extend e (fun p => N.factorization p.val) (fun _ => 0)
  refine ⟨n, hn, ps, es, ?_, ?_⟩
  · intro i
    by_cases h : ∃ p, e p = i
    · obtain ⟨p, rfl⟩ := h
      rw [show ps (e p) = p.val from e.injective.extend_apply _ _ _]
      have prime := Nat.prime_of_mem_primeFactors p.property
      exact ⟨prime, Or.inr (congruence n hn _ prime (Nat.dvd_of_mem_primeFactors p.property))⟩
    · have hp : ps i = 2 := Function.extend_apply' _ _ _ h
      have he : es i = 0 := Function.extend_apply' _ _ _ h
      exact ⟨hp.symm ▸ Nat.prime_two, Or.inl he⟩
  · refine (Nat.prod_primeFactors_coe_pow_factorization pos.ne').trans ?_
    apply Fintype.prod_of_injective e e.injective
    · intro i hi
      rw [show es i = 0 from Function.extend_apply' _ _ _ hi, pow_zero]
    · intro p
      simp only [ps, es, e.injective.extend_apply]

end OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1_H2_R1
