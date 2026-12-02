import OMAReductions.R_Erdos396_erdos_396_R40

/-! Kummer carry counts for disjoint types of base-p positions. -/

open Finset

private theorem borrowCriterion {k n q : ℕ} (hk : k ≤ n) (hq : 0 < q) :
    q ≤ k%q + (n-k)%q ↔ n%q < k%q := by
  have h := Nat.add_mod_add_ite k (n-k) q
  rw [show k+(n-k) = n by omega] at h
  have hrem := Nat.mod_lt (n-k) hq
  by_cases hc : q ≤ k%q + (n-k)%q
  · rw [if_pos hc] at h
    omega
  · rw [if_neg hc] at h
    omega

private theorem chooseBorrow {p : ℕ} (hp : p.Prime) {k n : ℕ} (hk : k ≤ n) :
    (n.choose k).factorization p =
      #{j ∈ Ico 1 (Nat.log p (2*n)+1) | n%p^j < k%p^j} := by
  have hb : Nat.log p n < Nat.log p (2*n)+1 :=
    (Nat.log_mono_right (by omega : n ≤ 2*n)).trans_lt (Nat.lt_succ_self _)
  rw [Nat.factorization_choose hp hk hb]
  congr 1
  exact filter_congr fun _ _ => borrowCriterion hk (pow_pos hp.pos _)

private theorem centralCarry {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.centralBinom.factorization p =
      #{j ∈ Ico 1 (Nat.log p (2*n)+1) | p^j ≤ 2*(n%p^j)} := by
  have h := Nat.factorization_choose hp (by omega : n ≤ 2*n)
    (Nat.lt_succ_self (Nat.log p (2*n)))
  rw [show 2*n-n=n by omega] at h
  simpa only [Nat.centralBinom, two_mul] using h

private theorem primeLePow {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) : p ≤ p^j := by
  simpa only [pow_one] using (pow_right_mono₀ hp.one_lt.le hj : p^1 ≤ p^j)

private theorem fallingBorrow {p k n : ℕ} (hp : p.Prime) (hk : k < n)
    (hl : 2*(k+1) ≤ p) :
    (n.descFactorial (k+1)).factorization p =
      #{j ∈ Ico 1 (Nat.log p (2*n)+1) | n%p^j < k+1} := by
  have hpk : k+1 < p := by omega
  have hz : (k+1).factorial.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => (not_le_of_gt hpk) (hp.dvd_factorial.1 h)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul
    (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne', Finsupp.add_apply, hz, zero_add,
    chooseBorrow hp (by omega)]
  congr 1
  apply filter_congr
  intro j hj
  rw [Nat.mod_eq_of_lt (hpk.trans_le (primeLePow hp (mem_Ico.mp hj).1))]

private theorem countBound {p k n : ℕ} (hp : p.Prime) (hk : k < n)
    (hl : 2*(k+1) ≤ p) :
    (n.descFactorial (k+1)).factorization p + n.centralBinom.factorization p ≤ Nat.log p (2*n) := by
  rw [fallingBorrow hp hk hl, centralCarry hp n]
  let S := Ico 1 (Nat.log p (2*n)+1)
  let A := S.filter fun j => n%p^j < k+1
  let B := S.filter fun j => p^j ≤ 2*(n%p^j)
  change A.card + B.card ≤ Nat.log p (2*n)
  have hab : Disjoint A B := by
    apply disjoint_left.mpr
    intro j ha hb
    obtain ⟨hj, ha'⟩ := mem_filter.mp ha
    have hb' := (mem_filter.mp hb).2
    have hpow := primeLePow hp (mem_Ico.mp hj).1
    omega
  have hsub : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hab]
  exact (card_le_card hsub).trans_eq (by simp [S, Nat.card_Ico])

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n p hk hp
    exact chooseBorrow hp (by omega)
  · intro k n p hk hp hl
    have hcount := countBound hp hk hl
    exact ⟨hcount, fun h => Nat.pow_le_of_le_log (by omega) (by omega)⟩
  · intro k n hk
    have hd0 : (n.descFactorial (k+1)) ≠ 0 :=
      (Nat.descFactorial_pos.2 (by omega)).ne'
    rw [← Nat.factorization_prime_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
    constructor
    · intro h
      refine ⟨fun p hp _ => h p hp, ?_⟩
      intro p hp hl
      simpa only [fallingBorrow hp hk hl, centralCarry hp n] using h p hp
    · rintro ⟨hsmall, hlarge⟩ p hp
      by_cases hl : 2*(k+1) ≤ p
      · rw [fallingBorrow hp hk hl, centralCarry hp n]
        exact hlarge p hp hl
      · exact hsmall p hp (by omega)
