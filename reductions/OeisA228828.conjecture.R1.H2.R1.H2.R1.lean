import OMAReductions.R_OeisA228828_conjecture_R1_H2_R1

/-!
# A one-divisor count and a collision estimate modulo 30

Write V(n) = n² + π(n). In a factorization of V(n) into two primes above X,
the smaller prime p lies in (X,n]. Translating by p turns its divisibility
test into p ∣ (n-p)² + π(n). Keep all inputs passing this one test, with no
condition on the cofactor.

For this larger sample of size N, write c(r) for its histogram of V(n)
modulo 30. The sum of c(r)² counts ordered collisions. The two open estimates
bound the size of the sample and the excess over the uniform collision count.
The eight reduced classes contain every product in question. For cutoff T,
sum (30c(r) - N - T)² on these classes and (30c(r) - N)² elsewhere.
Nonnegativity gives 60T times the mass on the eight classes at most
16NT + 9T², which is at most 57T² when N ≤ 3T.
-/

namespace OMA.R_OeisA228828_conjecture_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private def valAt (n : ℕ) : ℕ := n ^ 2 + Nat.primeCounting n

private noncomputable def sample (X : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun n =>
    ∃ p ∈ Ioc X n, p.Prime ∧ p ∣ (n - p) ^ 2 + Nat.primeCounting n

private def units30 : Finset ℕ := (range 30).filter fun r => r.Coprime 30

private lemma double_product (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : 2 * (a : ℤ) * b ≤ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    nlinarith only [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast h

private lemma histogram (c : ℕ → ℕ) (N T : ℕ)
    (hs : ∑ r ∈ range 30, c r = N) (hN : N ≤ 3 * T)
    (hc : 900 * (∑ r ∈ range 30, c r ^ 2) ≤ 30 * N ^ 2 + T ^ 2) :
    ∑ r ∈ units30, c r ≤ T := by
  have hu : units30 ⊆ range 30 := filter_subset _ _
  have h8 : units30.card = 8 := by decide
  by_cases hz : T = 0
  · exact (sum_le_sum_of_subset hu).trans (by omega)
  have h := sum_le_sum (s := range 30) (fun r _ =>
    show 60 * N * c r + (if r ∈ units30 then 60 * T * c r else 0) ≤
      900 * c r ^ 2 + N ^ 2 + (if r ∈ units30 then 2 * N * T + T ^ 2 else 0) from by
      by_cases hr : r ∈ units30
      · simp only [if_pos hr]
        nlinarith only [double_product (30 * c r) (N + T)]
      · simp only [if_neg hr, add_zero]
        nlinarith only [double_product (30 * c r) N])
  simp only [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hu, ← mul_sum,
    hs, sum_const, card_range, h8, smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left (c := 60 * T) _ (by omega)
  nlinarith only [h, hc, Nat.mul_le_mul_right T hN, Nat.zero_le (T ^ 2)]

private lemma shifted {n p : ℕ} (hp : p ≤ n) (hd : p ∣ valAt n) :
    p ∣ (n - p) ^ 2 + Nat.primeCounting n := by
  have he : valAt n = ((n - p) ^ 2 + Nat.primeCounting n) + p * (2 * (n - p) + p) := by
    unfold valAt
    conv => lhs; arg 1; arg 1; rw [← Nat.sub_add_cancel hp]
    ring
  rw [he] at hd
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hd

private lemma capture {X n p q : ℕ} (hX : 30 < X) (hn : n ∈ Ioc X (2 * X))
    (hp : p.Prime) (hq : q.Prime) (hXp : X < p) (hXq : X < q)
    (he : valAt n = p * q) :
    n ∈ sample X ∧ valAt n % 30 ∈ units30 := by
  constructor
  · refine mem_filter.mpr ⟨hn, ?_⟩
    have hor : p ≤ n ∨ q ≤ n := by
      by_contra! hb
      have hcount : Nat.primeCounting n ≤ n + 1 := Nat.count_le Nat.Prime
      have hnpos := (mem_Ioc.mp hn).1
      unfold valAt at he
      nlinarith [Nat.mul_le_mul (show n + 1 ≤ p by omega) (show n + 1 ≤ q by omega)]
    rcases hor with h | h
    · exact ⟨p, mem_Ioc.mpr ⟨hXp, h⟩, hp, shifted h (he ▸ dvd_mul_right p q)⟩
    · exact ⟨q, mem_Ioc.mpr ⟨hXq, h⟩, hq, shifted h (he ▸ dvd_mul_left q p)⟩
  · have hu (r : ℕ) (hr : r.Prime) (hXr : X < r) : r.Coprime 30 :=
      hr.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by decide : 0 < 30) hd
        omega
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd (valAt n % 30) 30 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm, he]
    exact (hu p hp hXp).mul_left (hu q hq hXq)

/-- Upper bound for the union of shifted divisibility tests. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B < X → (sample X).card ≤ 3 * (X / (4 * Nat.log 2 X))

/-- Upper bound for the excess of the ordered collision count over N²/30. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B < X →
    900 * (∑ r ∈ range 30, ((sample X).filter fun n => valAt n % 30 = r).card ^ 2) ≤
      30 * (sample X).card ^ 2 + (X / (4 * Nat.log 2 X)) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA228828_conjecture_R1_H2_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max 30 (max A B), fun X hX => ?_⟩
  let f := fun n => valAt n % 30
  let c := fun r => ((sample X).filter fun n => f n = r).card
  have hs : ∑ r ∈ range 30, c r = (sample X).card :=
    (card_eq_sum_card_fiberwise (f := f) (s := sample X) (t := range 30)
      (fun n _ => mem_range.mpr (Nat.mod_lt _ (by decide)))).symm
  have h := histogram c _ _ hs (ha X (by omega)) (hb X (by omega))
  change ∑ r ∈ units30, ((sample X).filter fun n => f n = r).card ≤ _ at h
  rw [sum_card_fiberwise_eq_card_filter] at h
  refine le_trans (card_le_card ?_) h
  intro n hn
  obtain ⟨hnI, p, q, hp, hq, hXp, hXq, he⟩ := mem_filter.mp hn
  exact mem_filter.mpr (capture (by omega) hnI hp hq hXp hXq he)

end OMA.R_OeisA228828_conjecture_R1_H2_R1_H2_R1
