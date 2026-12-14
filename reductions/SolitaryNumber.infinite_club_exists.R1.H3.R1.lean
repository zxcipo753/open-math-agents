import OMAReductions.R_SolitaryNumber_infinite_club_exists_R1
import Mathlib

/-!
# A sieve for the abundancy ratio two

Sieve the numbers 2^(n+1) - 1 at the cube root. A composite left over
has exactly two prime factors counted with multiplicity. A saving on
these pairs leaves enough primes to construct unbounded witnesses.
-/

namespace OMA.R_SolitaryNumber_infinite_club_exists_R1_H3_R1

open ArithmeticFunction Finset

private def block (N : ℕ) := (range N).filter fun n =>
  2 ≤ n ∧ (n+1).Prime ∧ mersenne (n+1) < (mersenne (n+1)).minFac ^ 3

/-- The number of survivors is unbounded. -/
def H1 : Prop := ∀ B : ℕ, ∃ N : ℕ, B < (block N).card

/-- A uniform saving on the number of balanced semiprimes in large blocks. -/
def H2 : Prop := ∃ K : ℕ, ∀ N : ℕ, K ≤ (block N).card →
  ∀ S : Finset ℕ, S ⊆ block N →
    (∀ n ∈ S, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧
      p*q = mersenne (n+1)) → 5 * S.card ≤ 4 * (block N).card

lemma pair {m : ℕ} (hm : 1 < m) (hr : m < m.minFac^3) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ p*q = m := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have pq : p ≤ q := Nat.minFac_le_div (by omega) hc
  have eq : p*q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have lt : q < p^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [eq, ← pow_succ']
    exact hr
  refine ⟨p,q,hp,?_,pq,lt,eq⟩
  by_contra h
  have hq := hp.two_le.trans pq
  have hd : q.minFac ∣ m := (Nat.minFac_dvd q).trans (eq ▸ dvd_mul_left q p)
  have hl : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd
  exact lt.not_ge ((Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) h))

lemma geom (n : ℕ) : (∑ i ∈ range n, 2^i : ℕ) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

theorem main : H1 → H2 → OMA.R_SolitaryNumber_infinite_club_exists_R1.H3 := by
  intro many bound
  obtain ⟨K,hK⟩ := bound
  refine ⟨2,1,by decide,by decide,by decide,Set.infinite_of_forall_exists_gt ?_⟩
  intro B
  obtain ⟨N,hN⟩ := many (K + 5 * (B+1))
  let S := (block N).filter fun n => ¬ (mersenne (n+1)).Prime
  have hs := hK N (by omega) S (filter_subset _ _) (by
    intro n hn
    obtain ⟨h, hc⟩ := mem_filter.mp hn
    obtain ⟨_,hn',_,hr⟩ := mem_filter.mp h
    exact pair (one_lt_mersenne.mpr (by omega)) hr hc)
  have ex : ∃ n ∈ block N, B < n ∧ (mersenne (n+1)).Prime := by
    by_contra! h
    have sub : block N ⊆ S ∪ range (B+1) := by
      intro n hn
      by_cases hb : B < n
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,h n hn hb⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    omega
  obtain ⟨n,hn,hb,hp⟩ := ex
  let p := mersenne (n+1)
  have h2 := (mem_filter.mp hn).2.1
  have big : 2 < p :=
    lt_trans (show 2 < mersenne 2 by decide) (mersenne_lt_mersenne.mpr (by omega))
  have lt := hb.trans (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right (2^n) hp.pos))
  refine ⟨2^n*p,⟨Nat.zero_lt_of_lt lt, ?_⟩,lt⟩
  have cp := ((Nat.coprime_primes Nat.prime_two hp).mpr big.ne).pow_left n
  have a : sigma 1 (2^n) = p := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    exact Nat.add_right_cancel ((geom (n+1)).trans (succ_mersenne (n+1)).symm)
  have b : sigma 1 p = 2^(n+1) := by
    have v := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at v
    rw [v, sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm, succ_mersenne]
  rw [one_mul, isMultiplicative_sigma.map_mul_of_coprime cp, a, b, pow_succ]
  ring

end OMA.R_SolitaryNumber_infinite_club_exists_R1_H3_R1
