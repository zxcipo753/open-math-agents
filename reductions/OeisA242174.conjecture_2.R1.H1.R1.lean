import OMAReductions.R_OeisA242174_conjecture_2_R1
import Mathlib

/-!
# Low digits and prime powers in binomial power sums

On the scale t³ ≤ n < 8t³, a prime p > 8t² leaves a quotient below t.
A digit congruence thus puts every such prime divisor in one of two sets.
The quotient rows together contribute at most (r+1)t² distinct primes,
unconditionally. Only zeros at the low digit need a counting estimate.
A separate bound on individual prime powers then rules out cubic smoothness
by comparison with the sum of the ordinary binomial coefficients.
-/

namespace OMA.R_OeisA242174_conjecture_2_R1_H1_R1

open Finset OeisA242174

private theorem extendRow (r n m : ℕ) (hr : 0 < r) (hm : n < m) :
    franel r n = ∑ k ∈ range m, n.choose k ^ r := by
  apply sum_subset (range_mono hm)
  intro k _ hk
  simp only [mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k), zero_pow hr.ne']

private theorem blocks (f : ℕ → ℕ) (p m : ℕ) :
    ∑ k ∈ range (m * p), f k = ∑ j ∈ range m, ∑ i ∈ range p, f (i + j * p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp only [add_comm (m * p)]

private theorem digit (r n p : ℕ) (hr : 0 < r) (hp : p.Prime) :
    franel r n ≡ franel r (n % p) * franel r (n / p) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : n < (n / p + 1) * p := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ n hp.pos
  rw [extendRow r n _ hr hn, blocks, extendRow r (n % p) p hr (Nat.mod_lt n hp.pos)]
  unfold franel
  rw [mul_sum]
  apply Nat.ModEq.sum
  intro j _
  rw [sum_mul]
  apply Nat.ModEq.sum
  intro i hi
  have hip := mem_range.mp hi
  have h := (Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := n) (k := i + j * p) (p := p)).pow r
  rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hip, Nat.add_mul_div_right _ _ hp.pos,
    Nat.div_eq_of_lt hip, zero_add, mul_pow] at h

private theorem lower (r n : ℕ) (hr : 0 < r) : 2 ^ n ≤ franel r n := by
  rw [← Nat.sum_range_choose]
  exact sum_le_sum fun k _ => Nat.le_self_pow hr.ne' (n.choose k)

private theorem supportBound (r j : ℕ) (hr : 0 < r) :
    (franel r j).primeFactors.card ≤ (r + 1) * j := by
  have hp : 0 < franel r j := lt_of_lt_of_le (by positivity) (lower r j hr)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (franel r j).primeFactors.card =
        ∏ _p ∈ (franel r j).primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ (franel r j).primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
    _ ≤ franel r j := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _)
    _ ≤ ∑ _k ∈ range (j + 1), (2 ^ j) ^ r :=
      sum_le_sum fun k _ => Nat.pow_le_pow_left (Nat.choose_le_two_pow j k) r
    _ = (j + 1) * (2 ^ j) ^ r := by simp
    _ ≤ 2 ^ j * (2 ^ j) ^ r := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ ((r + 1) * j) := by rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem quotientBound (r t : ℕ) (hr : 0 < r) :
    ((range t).biUnion fun j => (franel r j).primeFactors).card ≤ (r + 1) * t ^ 2 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ range t, (r + 1) * t :=
      sum_le_sum fun j hj => (supportBound r j hr).trans
        (Nat.mul_le_mul_left _ (mem_range.mp hj).le)
    _ = (r + 1) * t ^ 2 := by simp; ring

private theorem scale (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, t ^ 3 ≤ n ∧ n < 8 * t ^ 3 := by
  refine ⟨2 ^ Nat.log 8 n, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_log_le_self 8 hn.ne'
  · rw [← pow_mul, mul_comm (Nat.log 8 n), pow_mul, mul_comm 8]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 8) n |>.trans_le
      (by rw [pow_succ]; norm_num)

private theorem exponentBound (r t : ℕ) (ht : 0 < t) :
    t / (r + 11) * ((r + 10) * t ^ 2) < t ^ 3 := by
  have ha : t / (r + 11) * (r + 10) < t := by
    have hd := Nat.div_mul_le_self t (r + 11)
    by_cases hz : t / (r + 11) = 0
    · simpa [hz] using ht
    · nlinarith
  rw [← mul_assoc, show t ^ 3 = t * t ^ 2 by ring]
  exact Nat.mul_lt_mul_of_pos_right ha (by positivity)

/-- Count primes at which the low digit alone gives a modular zero. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 < r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, t ^ 3 ≤ n → n < 8 * t ^ 3 →
    ((Ioc (8 * t ^ 2) (n ^ 3)).filter fun p => p.Prime ∧ p ∣ franel r (n % p)).card ≤ t ^ 2

/-- Control the size of one primary component, independently of the number of primes. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 < r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, t ^ 3 ≤ n → n < 8 * t ^ 3 →
    ∀ p : ℕ, p.Prime → p ≤ n ^ 3 → p ^ (franel r n).factorization p ≤ 2 ^ (t / (r + 11))

theorem main : H1 → H2 → OMA.R_OeisA242174_conjecture_2_R1.H1 := by
  intro zeros powers r hr
  obtain ⟨N, hN⟩ := zeros r hr
  obtain ⟨M, hM⟩ := powers r hr
  refine ⟨max N M + 1, fun n hn => ?_⟩
  obtain ⟨t, hlo, hhi⟩ := scale n (by omega)
  have ht : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at hhi
  have hr' : 0 < r := by omega
  let F := franel r n
  have hF : 2 ^ n ≤ F := lower r n hr'
  have hpos : F ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2 ^ n) hF).ne'
  let L := (Ioc (8 * t ^ 2) (n ^ 3)).filter fun p => p.Prime ∧ p ∣ franel r (n % p)
  let Q := (range t).biUnion fun j => (franel r j).primeFactors
  have hl : L.card ≤ t ^ 2 := hN n (by omega) t hlo hhi
  have hq : Q.card ≤ (r + 1) * t ^ 2 := quotientBound r t hr'
  by_contra missing
  have small (p : ℕ) (hp : p ∈ F.primeFactors) : p ≤ n ^ 3 :=
    le_of_not_gt fun h => missing ⟨p, Nat.prime_of_mem_primeFactors hp, h,
      Nat.dvd_of_mem_primeFactors hp⟩
  have cover : F.primeFactors ⊆ Icc 1 (8 * t ^ 2) ∪ (L ∪ Q) := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases h : p ≤ 8 * t ^ 2
    · exact mem_union_left _ (mem_Icc.mpr ⟨prime.pos, h⟩)
    apply mem_union_right
    have hd := ((digit r n p hr' prime).dvd_iff (dvd_refl p)).mp
      (Nat.dvd_of_mem_primeFactors hp)
    rcases prime.dvd_mul.mp hd with hlow | hhigh
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge h, small p hp⟩,
        prime, hlow⟩)
    · have hdiv : n / p < t := by
        apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
        calc
          n < 8 * t ^ 3 := hhi
          _ = t * (8 * t ^ 2) := by ring
          _ ≤ t * p := Nat.mul_le_mul_left t (by omega)
      have hne : franel r (n / p) ≠ 0 :=
        (lt_of_lt_of_le (by positivity) (lower r (n / p) hr')).ne'
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨n / p, mem_range.mpr hdiv, prime.mem_primeFactors hhigh hne⟩)
  have count : F.primeFactors.card ≤ (r + 10) * t ^ 2 := by
    refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
    have hu := card_union_le L Q
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    linarith only [hu, hl, hq]
  have mass : F < 2 ^ n := by
    calc
      F = ∏ p ∈ F.primeFactors, p ^ F.factorization p := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hpos).symm
      _ ≤ ∏ _p ∈ F.primeFactors, 2 ^ (t / (r + 11)) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
          hM n (by omega) t hlo hhi p (Nat.prime_of_mem_primeFactors hp) (small p hp)
      _ = 2 ^ (t / (r + 11) * F.primeFactors.card) := by rw [prod_const, pow_mul]
      _ < 2 ^ n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
        ((Nat.mul_le_mul_left _ count).trans_lt ((exponentBound r t ht).trans_le hlo))
  exact mass.not_ge hF

end OMA.R_OeisA242174_conjecture_2_R1_H1_R1
