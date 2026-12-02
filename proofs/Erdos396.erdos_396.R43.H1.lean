import OMAReductions.R_Erdos396_erdos_396_R43

/-! A carry-free digit prefix bounds the prime valuation of a central binomial coefficient. -/

open Finset

private theorem carryFreePrefix {p n L : ℕ}
    (h : ∀ m : ℕ, m < L → 2 * ((n / p^m) % p) < p) :
    ∀ j : ℕ, j ≤ L → 2 * (n % p^j) < p^j := by
  intro j
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hd := h j (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    calc
      2 * (n % p^j + p^j * ((n / p^j) % p)) =
          2 * (n % p^j) + p^j * (2 * ((n / p^j) % p)) := by ring
      _ < p^j + p^j * (2 * ((n / p^j) % p)) := Nat.add_lt_add_right hprev _
      _ = p^j * (2 * ((n / p^j) % p) + 1) := by ring
      _ ≤ p^j * p := Nat.mul_le_mul_left _ (by omega)

-- Kummer's carry count omits every position in the given prefix.
private theorem carryCountBound {p n L : ℕ} (hp : p.Prime)
    (h : ∀ m : ℕ, m < L → 2 * ((n / p^m) % p) < p) :
    n.centralBinom.factorization p ≤ Nat.log p (2*n) - L := by
  rw [Nat.centralBinom,
    Nat.factorization_choose hp (show n ≤ 2*n by omega) (Nat.lt_succ_self _)]
  rw [show 2*n-n = n by omega]
  have hs :
      {j ∈ Ico 1 (Nat.log p (2*n) + 1) | p^j ≤ n % p^j + n % p^j} ⊆
        Ico (L+1) (Nat.log p (2*n) + 1) := by
    intro j hj
    obtain ⟨hjIco, hjCarry⟩ := mem_filter.mp hj
    refine mem_Ico.mpr ⟨?_, (mem_Ico.mp hjIco).2⟩
    by_contra! hle
    have hn := carryFreePrefix h j (by omega)
    omega
  exact (card_le_card hs).trans_eq (by simp [Nat.card_Ico])

private theorem smallBinomialNoPrime {p n L : ℕ} (hp : p.Prime)
    (hbound : n.centralBinom.factorization p ≤ Nat.log p (2*n) - L)
    (h : 2*n < p^L) : ¬ p ∣ n.centralBinom := by
  by_cases hn : n = 0
  · subst n
    simp [Nat.centralBinom, hp.ne_one]
  · have hlog : Nat.log p (2*n) < L := Nat.log_lt_of_lt_pow (by omega) h
    intro hd
    have hpv := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).1 hd
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R43.H1 := by
  constructor
  · intro p n L hp h
    have hb := carryCountBound hp h
    refine ⟨fun j hj => carryFreePrefix h j (by have := (mem_Ico.mp hj).2; omega),
      hb, smallBinomialNoPrime hp hb⟩
  · intro k n hkn
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    intro p L hp hd hprefix
    have hd0 : (n.descFactorial (k+1)) ≠ 0 :=
      (Nat.descFactorial_pos.2 (by omega)).ne'
    have hval := Nat.factorization_le_factorization_of_dvd_right (a := p) h hd0
      (Nat.centralBinom_ne_zero n)
    have hpositive := (hp.dvd_iff_one_le_factorization hd0).1 hd
    have hbound := carryCountBound hp hprefix
    exact Nat.pow_le_of_le_log (by omega) (by omega)
