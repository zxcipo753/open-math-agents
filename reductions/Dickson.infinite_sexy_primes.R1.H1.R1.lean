import OMAReductions.R_Dickson_infinite_sexy_primes_R1

/-!
A lower sieve for primes shifted by six.

The first input concerns only divisors of a squarefree product. It asks
for bounded lower weights of sufficient mass against the local densities.
The second is an average progression estimate at a logarithmically reduced
square-root level. The transfer below uses logarithmic prime weights and
accounts for multiplicities in the surviving shifted integers.
-/

namespace OMA.R_Dickson_infinite_sexy_primes_R1_H1_R1

open Finset

private lemma prod_bound (a : ℕ) (l : List ℕ) (h : ∀ b ∈ l, a ≤ b) :
    a ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h b (by simp)) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

private lemma short_list {X n : ℕ} (hn : 1 < n) (hu : n ≤ 2 * X + 6)
    (hs : (2 * X + 6) ^ 2 < n.minFac ^ 9) : n.primeFactorsList.length ≤ 4 := by
  have hp := Nat.minFac_prime hn.ne'
  have hprod : n.minFac ^ n.primeFactorsList.length ≤ n := by
    refine (prod_bound n.minFac n.primeFactorsList ?_).trans_eq
      (Nat.prod_primeFactorsList (by omega))
    intro b hb
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hb).two_le
      (Nat.dvd_of_mem_primeFactorsList hb)
  by_contra h
  have h5 := (Nat.pow_le_pow_right hp.pos (show 5 ≤ n.primeFactorsList.length by omega)).trans
    (hprod.trans hu)
  apply hs.not_ge
  calc
    n.minFac ^ 9 ≤ n.minFac ^ (5 * 2) := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (n.minFac ^ 5) ^ 2 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left h5 2

/-- A finite lower sieve with local density given by inverse totients. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let P := ∏ q ∈ (Icc 2 (2 * X + 6)).filter (fun q =>
      q.Prime ∧ q.Coprime 6 ∧ q ^ 9 ≤ (2 * X + 6) ^ 2), q
    let D := X.sqrt / (Nat.log 2 X) ^ 100
    let S := (Icc 1 D).filter fun d => d ∣ P ∧ d.Coprime 6
    ∃ w : ℕ → ℝ,
    (∀ d ∈ S, |w d| ≤ 1) ∧
    (∀ m : ℕ, m ∣ P → (∑ d ∈ S, if d ∣ m then w d else 0) ≤ if m = 1 then 1 else 0) ∧
    23 / 10 < Real.log X * ∑ d ∈ S, w d / (Nat.totient d : ℝ)

/-- Mean absolute error in the reduced residue class of minus six. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let D := X.sqrt / (Nat.log 2 X) ^ 100
    let A := (Ioc X (2 * X)).filter Nat.Prime
    let T (d : ℕ) := ∑ p ∈ A, if d ∣ p + 6 then Real.log p else 0
    Real.log X * (∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime 6),
      |T d - (X : ℝ) / Nat.totient d|) ≤ (X : ℝ) / 100

theorem main : H1 → H2 → OMA.R_Dickson_infinite_sexy_primes_R1.H1 := by
  let smallProduct (X : ℕ) : ℕ :=
    ∏ q ∈ (Icc 2 (2 * X + 6)).filter (fun q =>
      q.Prime ∧ q.Coprime 6 ∧ q ^ 9 ≤ (2 * X + 6) ^ 2), q
  let level (X : ℕ) : ℕ := X.sqrt / (Nat.log 2 X) ^ 100
  let support (X : ℕ) : Finset ℕ :=
    (Icc 1 (level X)).filter fun d => d ∣ smallProduct X ∧ d.Coprime 6
  let primesIn (X : ℕ) : Finset ℕ := (Ioc X (2 * X)).filter Nat.Prime
  let theta (X d : ℕ) : ℝ :=
    ∑ p ∈ primesIn X, if d ∣ p + 6 then Real.log p else 0
  let weight (X : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
    ∑ d ∈ support X, if d ∣ m then w d else 0

  have survives {X p : ℕ} (hx : 6 ≤ X) (hp : p ∈ primesIn X)
      (hg : Nat.gcd (p + 6) (smallProduct X) = 1) :
      (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 ∧ (p + 6).primeFactorsList.length ≤ 4 := by
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have hc : (p + 6).Coprime 6 :=
      Nat.coprime_add_self_left.mpr (hpr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
    have hs : (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 := by
      by_contra! h
      have hq := Nat.minFac_prime (show p + 6 ≠ 1 by omega)
      have hd := Nat.minFac_dvd (p + 6)
      have hd' : (p + 6).minFac ∣ smallProduct X := by
        apply dvd_prod_of_mem (fun q : ℕ => q)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,
          (Nat.minFac_le (by omega : 0 < p + 6)).trans (by omega)⟩,
          hq, hc.of_dvd_left hd, h⟩
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd hd hd'))
    exact ⟨hs, short_list (by omega) (by omega) hs⟩

  have interchange (X : ℕ) (w : ℕ → ℝ) :
      ∑ d ∈ support X, w d * theta X d =
        ∑ p ∈ primesIn X, Real.log p * weight X w (Nat.gcd (p + 6) (smallProduct X)) := by
    unfold theta weight
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun d hd => ?_
    have hd' := (mem_filter.mp hd).2.1
    simp [Nat.dvd_gcd_iff, hd', mul_ite, mul_comm]

  have log_bound {X p : ℕ} (hx : 2 ^ 100 ≤ X) (hp : p ∈ primesIn X) :
      Real.log p ≤ 101 / 100 * Real.log X := by
    have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hxp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 100)
      (show (2 : ℝ) ^ 100 ≤ X by exact_mod_cast hx)
    rw [Real.log_pow] at h
    have h' := Real.log_le_log (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos)
      (show (p : ℝ) ≤ 2 * X by exact_mod_cast hu)
    rw [Real.log_mul (by norm_num) hxp.ne'] at h'
    norm_num at h
    linarith

  have lower_bound {X : ℕ} (hx : 1 < X) (w : ℕ → ℝ)
      (hw : ∀ d ∈ support X, |w d| ≤ 1)
      (hm : 23 / 10 < Real.log X * ∑ d ∈ support X, w d / (Nat.totient d : ℝ))
      (he : Real.log X * (∑ d ∈ (Icc 1 (level X)).filter (fun d => d.Coprime 6),
        |theta X d - (X : ℝ) / Nat.totient d|) ≤ (X : ℝ) / 100) :
      229 / 100 * (X : ℝ) < Real.log X * ∑ d ∈ support X, w d * theta X d := by
    have hxp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hx)
    have hsum : (X : ℝ) * (∑ d ∈ support X, w d / (Nat.totient d : ℝ)) -
        (∑ d ∈ support X, w d * theta X d) ≤
        ∑ d ∈ (Icc 1 (level X)).filter (fun d => d.Coprime 6),
          |theta X d - (X : ℝ) / Nat.totient d| := by
      rw [mul_sum, ← sum_sub_distrib]
      refine le_trans (b := ∑ d ∈ support X, |theta X d - (X : ℝ) / Nat.totient d|) ?_ ?_
      · refine sum_le_sum fun d hd => ?_
        calc
          _ = -(w d * (theta X d - (X : ℝ) / Nat.totient d)) := by ring
          _ ≤ |w d * (theta X d - (X : ℝ) / Nat.totient d)| := neg_le_abs _
          _ ≤ _ := by
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd)
      · apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨hi, _, hc⟩ := mem_filter.mp hd
          exact mem_filter.mpr ⟨hi, hc⟩
        · exact fun _ _ _ => abs_nonneg _
    have hb := (mul_le_mul_of_nonneg_left hsum hl.le).trans he
    linarith only [hb, mul_lt_mul_of_pos_left hm hxp]

  rintro ⟨B, hs⟩ ⟨C, he⟩
  refine ⟨B + C + 2 ^ 100, ?_⟩
  intro X hx
  obtain ⟨w, hw, htest, hm⟩ := hs X (by omega)
  have hl := lower_bound (show 1 < X by omega) w hw hm (he X (by omega))
  rw [interchange] at hl
  let good (p : ℕ) := (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 ∧
    (p + 6).primeFactorsList.length ≤ 4
  let _ : DecidablePred good := fun p => by unfold good; infer_instance
  let pool := (primesIn X).filter good
  have hupper : (∑ p ∈ primesIn X,
      Real.log p * weight X w (Nat.gcd (p + 6) (smallProduct X))) ≤
      (pool.card : ℝ) * (101 / 100 * Real.log X) := by
    calc
      _ ≤ ∑ p ∈ primesIn X, if good p then 101 / 100 * Real.log X else 0 := by
        refine sum_le_sum fun p hp => ?_
        have hlog := Real.log_nonneg
          (show (1 : ℝ) ≤ p by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
        have ht := mul_le_mul_of_nonneg_left
          (htest _ (Nat.gcd_dvd_right (p + 6) (smallProduct X))) hlog
        split_ifs at ht with hg
        · rw [if_pos (show good p from survives (by omega) hp hg)]
          rw [mul_one] at ht
          exact ht.trans (log_bound (by omega) hp)
        · rw [mul_zero] at ht
          split
          · exact ht.trans (hlog.trans (log_bound (by omega) hp))
          · exact ht
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hlog := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have htotal := hl.trans_le (mul_le_mul_of_nonneg_left hupper hlog.le)
  have hp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hgoal : 9 * ((X : ℝ) / (Real.log X) ^ 2) < 4 * (pool.card : ℝ) := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [htotal, hp]
  dsimp [pool, primesIn, good] at hgoal
  rw [filter_filter] at hgoal
  exact hgoal

end OMA.R_Dickson_infinite_sexy_primes_R1_H1_R1
