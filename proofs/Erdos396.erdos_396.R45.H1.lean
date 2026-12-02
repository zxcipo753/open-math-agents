import OMAReductions.R_Erdos396_erdos_396_R45

/-! Legendre's floor sums for central binomial coefficients and falling factorials. -/

open Finset

private theorem floorDouble (n q : ℕ) (hq : 0 < q) :
    2*n/q - 2*(n/q) = if q ≤ 2*(n%q) then 1 else 0 := by
  simp only [two_mul, Nat.add_div hq, Nat.add_sub_cancel_left]

private theorem floorShortInterval (n k q : ℕ) (hkn : k ≤ n) (hkq : k < q) :
    n/q - (n-k)/q ≤ 1 := by
  have h := Nat.add_div_le_div_add_div_add_one (n-k) k q
  rw [Nat.sub_add_cancel hkn, Nat.div_eq_of_lt hkq, add_zero] at h
  omega

private theorem sumDifference (s : Finset ℕ) (f g : ℕ → ℕ) (a : ℕ)
    (hle : ∀ j ∈ s, g j ≤ f j) (hadd : ∑ j ∈ s, f j = a + ∑ j ∈ s, g j) :
    a = ∑ j ∈ s, (f j - g j) := by
  rw [Finset.sum_tsub_distrib s hle, hadd, Nat.add_sub_cancel]

private theorem centralFloor {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.centralBinom.factorization p =
      ∑ j ∈ Ico 1 (Nat.log p (2*n)+1), (2*n/p^j - 2*(n/p^j)) := by
  let B := Nat.log p (2*n)+1
  have hbin : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have hnat : Nat.log p n < B :=
    (Nat.log_mono_right (by omega : n ≤ 2*n)).trans_lt (Nat.lt_succ_self _)
  have hdouble : Nat.log p (2*n) < B := Nat.lt_succ_self _
  have hv : (2*n).factorial.factorization p =
      n.centralBinom.factorization p + 2*n.factorial.factorization p := by
    rw [← hbin, Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n)
      (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
      Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, Finsupp.add_apply]
    omega
  rw [Nat.factorization_factorial hp hdouble, Nat.factorization_factorial hp hnat,
    Finset.mul_sum] at hv
  apply sumDifference _ _ _ _ ?_ hv
  intro j _
  simpa only [two_mul] using Nat.div_add_div_le_add_div (x := n) (y := n) (z := p^j)

private theorem fallingFloor {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : k ≤ n) :
    (n.descFactorial k).factorization p =
      ∑ j ∈ Ico 1 (Nat.log p (2*n)+1), (n/p^j - (n-k)/p^j) := by
  let B := Nat.log p (2*n)+1
  have hn : Nat.log p n < B :=
    (Nat.log_mono_right (by omega : n ≤ 2*n)).trans_lt (Nat.lt_succ_self _)
  have hsub : Nat.log p (n-k) < B :=
    (Nat.log_mono_right (Nat.sub_le n k)).trans_lt hn
  have hv : n.factorial.factorization p =
      (n.descFactorial k).factorization p + (n-k).factorial.factorization p := by
    rw [← Nat.factorial_mul_descFactorial hk, Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.2 hk).ne', Finsupp.add_apply,
      add_comm]
  rw [Nat.factorization_factorial hp hn, Nat.factorization_factorial hp hsub] at hv
  exact sumDifference _ _ _ _ (fun j _ => Nat.div_le_div_right (Nat.sub_le n k)) hv

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45.H1 := by
  constructor
  · intro p k n hp hkn
    refine ⟨?_, centralFloor hp n, fallingFloor hp n (k+1) (by omega)⟩
    intro j _
    exact ⟨floorDouble n (p^j) (pow_pos hp.pos _),
      floorShortInterval n (k+1) (p^j) (by omega)⟩
  · intro k n hkn
    have hd0 : (n.descFactorial (k+1)) ≠ 0 :=
      (Nat.descFactorial_pos.2 (by omega)).ne'
    rw [← Nat.factorization_prime_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
    constructor
    · intro h p hp _
      simpa only [centralFloor hp, fallingFloor hp n (k+1) (by omega)] using h p hp
    · intro h p hp
      by_cases hd : p ∣ n.descFactorial (k+1)
      · rw [centralFloor hp, fallingFloor hp n (k+1) (by omega)]
        exact h p hp hd
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
