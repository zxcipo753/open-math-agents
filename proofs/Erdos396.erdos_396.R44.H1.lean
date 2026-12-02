import OMAReductions.R_Erdos396_erdos_396_R44

/-! Prime-power bounds from the valuation of a central binomial coefficient. -/

private theorem centralFactorial (p n : ℕ) :
    (2*n).factorial.factorization p =
      n.centralBinom.factorization p + 2 * n.factorial.factorization p := by
  have hf : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← hf, Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n)
    (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
    Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n),
    Finsupp.add_apply, Finsupp.add_apply]
  omega

-- Scaling n by p adds 2n to the valuation of (2n)! and n to that of n!.
private theorem centralPrimeMul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p*n).centralBinom.factorization p = n.centralBinom.factorization p := by
  have h := centralFactorial p (p*n)
  rw [show 2*(p*n) = p*(2*n) by ring, Nat.factorization_factorial_mul hp,
    Nat.factorization_factorial_mul hp] at h
  have h' := centralFactorial p n
  omega

private theorem centralPrimePowMul {p : ℕ} (hp : p.Prime) (a m : ℕ) :
    (p^a*m).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, centralPrimeMul hp, ih]

private theorem centralQuotient {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.centralBinom.factorization p =
      (n / p^n.factorization p).centralBinom.factorization p := by
  have h := centralPrimePowMul hp (n.factorization p) (n / p^n.factorization p)
  rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at h
  exact h

-- If p^a divides n and 0 < i < p^a, the first failing prime power for i also fails for n - i.
private theorem subtractValuation {p n a i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hin : i < n) (hia : i < p^a) (hd : p^a ∣ n) :
    (n-i).factorization p = i.factorization p := by
  let b := i.factorization p
  have hb : b < a := by
    by_contra! h
    exact (not_le_of_gt hia) (Nat.le_of_dvd hi ((hp.pow_dvd_iff_le_factorization hi.ne').2 h))
  have hni : 0 < n-i := Nat.sub_pos_of_lt hin
  have hdvd (j : ℕ) (hj : j ≤ a) : p^j ∣ n := (pow_dvd_pow p hj).trans hd
  have he : n-i+i = n := Nat.sub_add_cancel hin.le
  apply le_antisymm
  · by_contra! h
    have hh : p^(b+1) ∣ n-i := (hp.pow_dvd_iff_le_factorization hni.ne').2 (by omega)
    have hk : p^(b+1) ∣ i := (Nat.dvd_add_iff_right hh).2 (by rw [he]; exact hdvd _ hb)
    have hk' := (hp.pow_dvd_iff_le_factorization hi.ne').1 hk
    change b+1 ≤ b at hk'
    omega
  · apply (hp.pow_dvd_iff_le_factorization hni.ne').1
    have hh : p^b ∣ i := (hp.pow_dvd_iff_le_factorization hi.ne').2 le_rfl
    exact (Nat.dvd_add_iff_left hh).2 (by rw [he]; exact hdvd _ hb.le)

private theorem fallingValuation {p : ℕ} (hp : p.Prime) (n k : ℕ)
    (hkn : k < n) (hkp : k < p^n.factorization p) :
    (n.descFactorial (k+1)).factorization p =
      n.factorization p + k.factorial.factorization p := by
  induction k with
  | zero => simp [Nat.descFactorial_succ]
  | succ k ih =>
    have hs := subtractValuation hp (Nat.succ_pos k) hkn hkp (Nat.ordProj_dvd n p)
    rw [Nat.descFactorial_succ, Nat.factorial_succ,
      Nat.factorization_mul (Nat.sub_pos_of_lt hkn).ne'
        (Nat.descFactorial_pos.2 (by omega)).ne',
      Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
      Finsupp.add_apply, Finsupp.add_apply, hs, ih (by omega) (by omega)]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := by
  constructor
  · intro p k n hp hkn
    exact ⟨centralQuotient hp n, fallingValuation hp n k hkn⟩
  · intro k n hkn
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    intro p hp hk
    let a := n.factorization p
    let m := n / p^a
    have hm : p^a*m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hmpos : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, mul_zero] at hm
      exact (Nat.ne_of_gt ((Nat.zero_le k).trans_lt hkn)) hm.symm
    have h0 : (n.descFactorial (k+1)) ≠ 0 :=
      (Nat.descFactorial_pos.2 (by omega)).ne'
    have hf := (Nat.factorization_le_iff_dvd h0 (Nat.centralBinom_ne_zero n)).2 h p
    rw [fallingValuation hp n k hkn hk, centralQuotient hp n] at hf
    change a + k.factorial.factorization p ≤ m.centralBinom.factorization p at hf
    have hb : p^m.centralBinom.factorization p ≤ 2*m :=
      Nat.pow_factorization_choose_le (Nat.mul_pos (by decide : 0 < 2) hmpos)
    have hh := (Nat.pow_le_pow_right hp.pos hf).trans hb
    calc
      p^(2*a + k.factorial.factorization p) = p^a * p^(a+k.factorial.factorization p) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ p^a * (2*m) := Nat.mul_le_mul_left _ hh
      _ = 2*n := by rw [← hm]; ring
