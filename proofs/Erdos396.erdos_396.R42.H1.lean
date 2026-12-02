import OMAReductions.R_Erdos396_erdos_396_R42

/-! A block of trailing high digits supplies the required Kummer carries. -/

open Finset

-- A number within A of a multiple of q doubles with a carry when 2A ≤ q.
private theorem nearMultipleCarry {x A Q q : ℕ} (hq : 0 < q) (hd : q ∣ Q)
    (hx : x < Q) (h : Q ≤ x+A) (hA : 2*A ≤ q) :
    q ≤ 2*(x%q) := by
  let u := x+A-Q
  have hu : u < A := by dsimp [u]; omega
  have huq : u < q := by omega
  have he : x+A = Q+u := by dsimp [u]; omega
  have hmod : (x%q + A)%q = u := by
    rw [Nat.mod_add_mod, he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add]
    simp [Nat.mod_eq_of_lt huq]
  have hs : q ≤ x%q + A := by
    by_contra! hf
    rw [Nat.mod_eq_of_lt hf] at hmod
    omega
  omega

private theorem carryBlock {p n a r : ℕ} (hp : p.Prime)
    (h : p^(a+r) ≤ n%p^(a+r) + p^a) :
    r ≤ n.centralBinom.factorization p := by
  let B := max (Nat.log p (2*n)+1) (a+r+1)
  have hb : Nat.log p (2*n) < B :=
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  rw [Nat.centralBinom, Nat.factorization_choose hp (show n ≤ 2*n by omega) hb]
  rw [show 2*n-n=n by omega]
  have hsub : Ico (a+1) (a+r+1) ⊆
      {j ∈ Ico 1 B | p^j ≤ n%p^j + n%p^j} := by
    intro j hj
    obtain ⟨hja, hjr⟩ := mem_Ico.mp hj
    have hB : a+r+1 ≤ B := le_max_right _ _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hpow : 2 * p^a ≤ p^j := calc
      2 * p^a ≤ p * p^a := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(a+1) := (pow_succ' p a).symm
      _ ≤ p^j := pow_right_mono₀ hp.one_lt.le hja
    have hd : p^j ∣ p^(a+r) := pow_dvd_pow _ (by omega)
    have hh := nearMultipleCarry (pow_pos hp.pos j) hd
      (Nat.mod_lt n (pow_pos hp.pos _)) h hpow
    rw [Nat.mod_mod_of_dvd n hd] at hh
    omega
  simpa [Nat.card_Ico] using card_le_card hsub

-- The first power of p that fails to divide u still fails to divide its shift.
private theorem periodicValuation (p L q u : ℕ) (hp : p.Prime)
    (hu : 0 < u) (hL : u < p ^ L) :
    u.factorization p < L ∧ (p ^ L * q + u).factorization p = u.factorization p := by
  let a := u.factorization p
  have hshift : 0 < p ^ L * q + u := by omega
  have ha : a < L := by
    by_contra! hb
    have hd := (hp.pow_dvd_iff_le_factorization hu.ne').2 hb
    exact (not_le_of_gt hL) (Nat.le_of_dvd hu hd)
  have hdShift (j : ℕ) (hj : j ≤ L) : p ^ j ∣ p ^ L * q :=
    dvd_mul_of_dvd_left (pow_dvd_pow p hj) q
  have hf : a ≤ (p ^ L * q + u).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hshift.ne').1
    exact dvd_add (hdShift a ha.le) ((hp.pow_dvd_iff_le_factorization hu.ne').2 le_rfl)
  have hg : (p ^ L * q + u).factorization p ≤ a := by
    by_contra! hc
    have hd : p ^ (a+1) ∣ p ^ L * q + u :=
      (hp.pow_dvd_iff_le_factorization hshift.ne').2 (by omega)
    have hdu : p ^ (a+1) ∣ u := (Nat.dvd_add_iff_right (hdShift (a+1) ha)).2 hd
    have hin := (hp.pow_dvd_iff_le_factorization hu.ne').1 hdu
    change a + 1 ≤ a at hin
    omega
  exact ⟨ha, le_antisymm hg hf⟩

private theorem periodicFalling (p k L q m : ℕ) (hp : p.Prime)
    (hm : k < m) (hpL : m < p ^ L) :
    ((p ^ L * q + m).descFactorial (k+1)).factorization p =
      (m.descFactorial (k+1)).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod_apply (fun i hi => by
      have hi' := mem_range.mp hi
      omega),
    Nat.factorization_prod_apply (fun i hi => by
      have hi' := mem_range.mp hi
      omega)]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [show p ^ L * q + m - i = p ^ L * q + (m - i) by omega]
  exact (periodicValuation p L q (m-i) hp (by omega) (by omega)).2

private theorem factorialResidue (k n p L : ℕ) (hp : p.Prime)
    (hL : k+1 < p^L) (hr : n % p^L = k+1) :
    (n.descFactorial (k+1)).factorization p = ((k+1).factorial).factorization p := by
  have hn : p^L * (n / p^L) + (k+1) = n := by
    rw [← hr, add_comm, Nat.mod_add_div]
  have hf := periodicFalling p k L (n / p^L) (k+1) hp (by omega) hL
  rw [hn, Nat.descFactorial_self] at hf
  exact hf

private theorem residuePayoff {p k n a : ℕ} (hp : p.Prime) (hkn : k < n)
    (ha : k+1 < p^a)
    (hr : n%p^(a+(k+1).factorial.factorization p) =
      (p^((k+1).factorial.factorization p)-1)*p^a + (k+1)) :
    (n.descFactorial (k+1)).factorization p = (k+1).factorial.factorization p ∧
      (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p := by
  let v := (k+1).factorial.factorization p
  change n%p^(a+v) = (p^v-1)*p^a + (k+1) at hr
  have hd : p^a ∣ p^(a+v) := pow_dvd_pow _ (by omega)
  have hsmall : n%p^a = k+1 := by
    rw [← Nat.mod_mod_of_dvd n hd, hr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
  have hf := factorialResidue k n p a hp ha hsmall
  refine ⟨hf, hf ▸ ?_⟩
  change v ≤ n.centralBinom.factorization p
  apply carryBlock (a := a) hp
  rw [hr, pow_add, mul_comm (p^a) (p^v)]
  have hpos : 1 ≤ p^v := pow_pos hp.pos _
  have he : p^v = p^v-1+1 := by omega
  conv =>
    lhs
    rw [he, add_mul, one_mul]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R42.H1 := by
  refine ⟨fun _ _ _ _ hp h => carryBlock hp h, ?_, ?_⟩
  · intro p k n a hp hkn ha hr
    exact residuePayoff hp hkn ha hr
  · intro k n hkn h
    have hD : (n.descFactorial (k+1)) ≠ 0 :=
      (Nat.descFactorial_pos.2 (by omega)).ne'
    apply (Nat.factorization_prime_le_iff_dvd hD (Nat.centralBinom_ne_zero n)).1
    intro p hp
    by_cases hd : p ∣ n.descFactorial (k+1)
    · obtain ⟨a, ha, hr⟩ | hdirect := h p hp hd
      · exact (residuePayoff hp hkn ha hr).2
      · exact hdirect
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
