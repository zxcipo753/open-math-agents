import OMAStatements.S_opg_sum_of_prime_and_semiprime_conjecture

/-!
Sieve the complements of odd primes at the fifth root of the target.
The signed sum separates even and odd factor counts, with multiplicity.
An even count above two forces a small divisor pair: the first two
factors a ≤ b satisfy a b³ < n, even when they coincide. Counting these
incidences by modulus gives a one-sided error estimate. The three open
estimates below would leave at least one twentieth of the sifted set.
The finite range through 1000 is handled by eleven fixed products.
-/

namespace OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R2

open Finset OMA.S_opg_sum_of_prime_and_semiprime_conjecture

private def pairs : List (ℕ × ℕ) :=
  [(3,3), (5,5), (7,11), (17,19), (3,29), (5,11), (17,23), (3,11), (3,7), (11,11), (3,5)]

private def tiny : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

private def checkPrime (p : ℕ) : Bool :=
  tiny.contains p || (2 ≤ p && Nat.gcd p (Nat.factorial 31) == 1)

private lemma sound {p : ℕ} (hp : p ≤ 1000) (h : checkPrime p = true) : p.Prime := by
  rw [checkPrime, Bool.or_eq_true] at h
  rcases h with h | h
  · have ht : ∀ q ∈ tiny, Nat.Prime q := by decide
    exact ht p (by simpa using h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hle hdvd => ?_⟩
    have hs : p.sqrt < 32 := Nat.sqrt_lt.mpr (by omega)
    have hh := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 31))
    rw [h.2, Nat.dvd_one] at hh
    omega

private def test (k : ℕ) : Bool :=
  pairs.any (fun t => checkPrime (2 * k + 12 - t.1 * t.2))

private def block (k : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => test (k+r) && block k r

private lemma block_spec (k r : ℕ) (h : block k r = true) (j : ℕ)
    (lo : k ≤ j) (hi : j < k+r) : test j = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [block, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (show j ≤ k+r by omega) with e | e
    · exact e.symm ▸ h.1
    · exact ih h.2 e

private theorem finite_check (k : ℕ) (hk : k < 495) : test k = true := by
  have cert : block 0 495 = true := by decide +kernel
  exact block_spec _ _ cert k (Nat.zero_le _) hk

private theorem small (n : ℕ) (hn : 10 < n) (he : Even n) (hb : n ≤ 1000) :
    ∃ p s : ℕ, p.Prime ∧ Odd p ∧ IsSemiprime s ∧ Odd s ∧ p + s = n := by
  rw [Nat.even_iff] at he
  let k : Fin 495 := ⟨n / 2 - 6, by omega⟩
  have hk : 2 * k.val + 12 = n := by dsimp [k]; omega
  have hc := finite_check k.val k.isLt
  unfold test at hc
  rw [hk] at hc
  obtain ⟨⟨a,b⟩, hab, hp⟩ := List.any_eq_true.mp hc
  have hspec : ∀ t ∈ pairs, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ (t.1 * t.2) % 2 = 1 := by
    decide
  obtain ⟨ha, hb', ho⟩ := hspec (a,b) hab
  have hpr : (n - a*b).Prime := sound (by omega) hp
  have hpos := hpr.two_le
  change (a*b) % 2 = 1 at ho
  exact ⟨_, _, hpr, Nat.odd_iff.mpr (by omega), ⟨a,b,ha,hb',rfl⟩, Nat.odd_iff.mpr ho, by omega⟩

private def moduli (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ n < t.1 ^ 5 ∧ t.1 * t.2 ^ 3 < n

private lemma charge {m n : ℕ} (hm : 1 < m) (hlt : m < n)
    (hr : n < m.minFac ^ 5) (hbad : ¬ IsSemiprime m) :
    1 + (-1 : ℤ) ^ m.primeFactorsList.length ≤
      2 * (((moduli n).filter fun t => t.1 * t.2 ∣ m).card : ℤ) := by
  have prod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have sorted := (Nat.primeFactorsList_sorted m).pairwise
  have hp : ∀ x ∈ m.primeFactorsList, x.Prime ∧ x ∣ m :=
    fun _ hx => (Nat.mem_primeFactorsList (by omega)).mp hx
  match e : m.primeFactorsList with
  | [] => rw [e, List.prod_nil] at prod; omega
  | [_] => simp
  | [a,b] =>
    rw [e] at hp prod
    exact (hbad ⟨a,b,(hp a (by simp)).1,(hp b (by simp)).1,by simpa using prod⟩).elim
  | [_,_,_] => norm_num
  | a :: b :: c :: d :: l =>
    rw [e] at hp prod sorted
    obtain ⟨ha,had⟩ := hp a (by simp)
    obtain ⟨hb,hbd⟩ := hp b (by simp)
    obtain ⟨sa, sb⟩ := List.pairwise_cons.mp sorted
    have ab : a ≤ b := sa b (by simp)
    have bc : b ≤ c := (List.pairwise_cons.mp sb).1 c (by simp)
    have bd : b ≤ d := (List.pairwise_cons.mp sb).1 d (by simp)
    have hl : 1 ≤ l.prod := List.prod_pos fun x hx => (hp x (by simp [hx])).1.pos
    simp only [List.prod_cons] at prod
    have bound : a * b ^ 3 < n := by
      calc
        a * b ^ 3 = a * (b * (b * (b * 1))) := by ring
        _ ≤ a * (b * (c * (d * l.prod))) := by gcongr
        _ = m := prod
        _ < n := hlt
    have hpair : (a,b) ∈ (moduli n).filter (fun t => t.1 * t.2 ∣ m) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,
        mem_range.mpr ?_⟩, ha, hb, ab, ?_, bound⟩, ?_⟩
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) had) hlt
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hbd) hlt
      · exact lt_of_lt_of_le hr (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd ha.two_le had) 5)
      · exact ⟨c * (d * l.prod), by simpa only [mul_assoc] using prod.symm⟩
    have count := card_pos.mpr ⟨_,hpair⟩
    have sign : (-1 : ℤ) ^ (a :: b :: c :: d :: l).length ≤ 1 := by
      rcases neg_one_pow_eq_or ℤ (a :: b :: c :: d :: l).length with h | h <;> omega
    omega

private lemma incidence (n : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (((moduli n).filter fun t => t.1 * t.2 ∣ n - p).card : ℤ)) =
      ((∑ t ∈ moduli n, (S.filter fun p => t.1 * t.2 ∣ n - p).card : ℕ) : ℤ) := by
  simp only [Nat.cast_sum, ← Finset.sum_boole]
  exact sum_comm

/-- Lower bound for the sifted set. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n →
    let S := (Icc 3 (n - 3)).filter fun p => p.Prime ∧ n < (n - p).minFac ^ 5
    n ≤ S.card * (Nat.log 2 n) ^ 2

/-- A one-sided bound on the signed factor-count sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n →
    let S := (Icc 3 (n - 3)).filter fun p => p.Prime ∧ n < (n - p).minFac ^ 5
    0 ≤ (S.card : ℤ) + 2 * ∑ p ∈ S, (-1 : ℤ) ^ (n - p).primeFactorsList.length

/-- Upper bound for the sum of sifted progression counts, including square moduli. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n →
    let S := (Icc 3 (n - 3)).filter fun p => p.Prime ∧ n < (n - p).minFac ^ 5
    let D := ((range n) ×ˢ (range n)).filter fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ n < t.1 ^ 5 ∧ t.1 * t.2 ^ 3 < n
    5 * (∑ t ∈ D, (S.filter fun p => t.1 * t.2 ∣ n - p).card) ≤ S.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_sum_of_prime_and_semiprime_conjecture.main := by
  intro h1 h2 h3 n hn he
  by_cases hb : n ≤ 1000
  · exact small n hn he hb
  have hn' : 1000 < n := by omega
  let S := (Icc 3 (n - 3)).filter fun p => p.Prime ∧ n < (n - p).minFac ^ 5
  have mass : n ≤ S.card * (Nat.log 2 n) ^ 2 := h1 n hn' he
  have pos : 0 < S.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at mass
    omega
  have parity : 0 ≤ (S.card : ℤ) + 2 * ∑ p ∈ S, (-1 : ℤ) ^ (n - p).primeFactorsList.length :=
    h2 n hn' he
  have error : 5 * (∑ t ∈ moduli n, (S.filter fun p => t.1 * t.2 ∣ n - p).card) ≤ S.card :=
    h3 n hn' he
  by_contra h
  have bound : (∑ p ∈ S, (1 + (-1 : ℤ) ^ (n - p).primeFactorsList.length)) ≤
      ∑ p ∈ S, 2 * (((moduli n).filter fun t => t.1 * t.2 ∣ n - p).card : ℤ) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hi, hpr, hr⟩ := mem_filter.mp hp
    obtain ⟨lo, up⟩ := mem_Icc.mp hi
    refine charge (by omega) (by omega) hr fun hs => ?_
    have ho := hpr.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff] at he
    exact h ⟨p, n-p, hpr, Nat.odd_iff.mpr ho, hs, Nat.odd_iff.mpr (by omega), by omega⟩
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, incidence] at bound
  omega

end OMA.R_opg_sum_of_prime_and_semiprime_conjecture_R2
