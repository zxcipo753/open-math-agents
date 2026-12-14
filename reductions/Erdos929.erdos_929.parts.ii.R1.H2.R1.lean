import OMAReductions.R_Erdos929_erdos_929_parts_ii_R1

/-!
Sieve an interval of length K = 2^(bd) in stages, raising the prime
cutoff from 2^(bj) to 2^(b(j+1)). A prime is exceptional if it hits
more than three times its proportional share of the current survivors.

The primorial bound controls all ordinary primes together once j ≥ 24.
Only exceptional incidences require distributional information in the
later stages. A factor of four lost per stage fits in the spare factor
b between the two density thresholds, since d is fixed before b grows.
-/

namespace OMA.R_Erdos929_erdos_929_parts_ii_R1_H2_R1

open Finset
open scoped Classical

/-- Initial lower sieve estimate at a cutoff at most K^(1/4). -/
def H1 : Prop :=
  ∀ d : ℕ, 96 ≤ d → ∃ B : ℕ, ∀ b ≥ B, ∀ n : ℕ,
    let K : ℕ := 2 ^ (b * d)
    let S := (Icc 1 K).filter fun i => ∀ p ∈ Nat.primesLE (2 ^ (b * 24)), ¬ p ∣ n + i
    K ≤ b ^ 2 * S.card

/-- For a sufficiently dense sifted interval, the total incidence count
from exceptional primes in a single band is at most a quarter of its size. -/
def H2 : Prop :=
  ∀ d : ℕ, 96 ≤ d → ∃ B : ℕ, ∀ b ≥ B, ∀ n j : ℕ, 24 ≤ j → j + 1 < d →
    let K : ℕ := 2 ^ (b * d)
    let S := (Icc 1 K).filter fun i => ∀ p ∈ Nat.primesLE (2 ^ (b * j)), ¬ p ∣ n + i
    let P := (Nat.primesLE (2 ^ (b * (j + 1)))).filter fun p => 2 ^ (b * j) < p
    let L := fun p : ℕ => (S.filter fun i => p ∣ n + i).card
    K ≤ b ^ 3 * S.card →
      4 * (∑ p ∈ P with 3 * S.card < p * L p, L p) ≤ S.card

lemma dyadic_count (a : ℕ) (P : Finset ℕ)
    (hp : P ⊆ Nat.primesLE (2 ^ (a + 1))) (hl : ∀ p ∈ P, 2 ^ a < p) :
    a * P.card ≤ 4 * 2 ^ a := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (a * P.card) = ∏ _p ∈ P, 2 ^ a := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ P, p := prod_le_prod (by intros; exact Nat.zero_le _) fun p h => (hl p h).le
    _ ≤ primorial (2 ^ (a + 1)) := by
      apply prod_le_prod_of_subset_of_one_le' hp
      exact fun p h _ => (Nat.mem_primesLE.mp h).2.one_lt.le
    _ ≤ 4 ^ (2 ^ (a + 1)) := primorial_le_four_pow _
    _ = 2 ^ (4 * 2 ^ a) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      congr 1
      rw [pow_succ]
      ring

lemma ordinary (a r C : ℕ) (L : ℕ → ℕ) (P : Finset ℕ)
    (hp : P ⊆ Nat.primesLE (2 ^ (a + r))) (hl : ∀ p ∈ P, 2 ^ a < p)
    (ho : ∀ p ∈ P, p * L p ≤ 3 * C) :
    a * (∑ p ∈ P, L p) ≤ r * (12 * C) := by
  induction r generalizing P with
  | zero =>
    have he : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
      (hl p h).not_ge (Nat.mem_primesLE.mp (hp h)).1
    simp [he]
  | succ r ih =>
    let T := P.filter fun p => 2 ^ (a + r) < p
    have ht : T ⊆ P := filter_subset _ _
    have hc := dyadic_count (a+r) T (ht.trans hp) fun _ h => (mem_filter.mp h).2
    have hsum : 2 ^ (a+r) * (∑ p ∈ T, L p) ≤ T.card * (3 * C) := by
      rw [mul_sum, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun p h =>
        (Nat.mul_le_mul_right _ (le_of_lt (mem_filter.mp h).2)).trans (ho p (ht h))
    have hup : a * (∑ p ∈ T, L p) ≤ 12 * C := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ) ^ (a+r))
      calc
        _ = a * (2 ^ (a+r) * (∑ p ∈ T, L p)) := by ring
        _ ≤ (a+r) * (T.card * (3*C)) := Nat.mul_le_mul (by omega) hsum
        _ ≤ 4 * 2 ^ (a+r) * (3*C) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hc
        _ = _ := by ring
    have hlo := ih (P.filter fun p => ¬ 2 ^ (a + r) < p)
      (fun p h => Nat.mem_primesLE.mpr ⟨le_of_not_gt (mem_filter.mp h).2,
        (Nat.mem_primesLE.mp (hp (mem_filter.mp h).1)).2⟩)
      (fun p h => hl p (mem_filter.mp h).1) (fun p h => ho p (mem_filter.mp h).1)
    rw [← sum_filter_add_sum_filter_not P (fun p => 2 ^ (a + r) < p) L, mul_add,
      Nat.succ_mul, add_comm _ (12 * C)]
    exact Nat.add_le_add hup hlo

lemma band (b j C : ℕ) (hb : 0 < b) (hj : 24 ≤ j) (L : ℕ → ℕ)
    (P : Finset ℕ) (hp : P ⊆ Nat.primesLE (2 ^ (b * (j + 1))))
    (hl : ∀ p ∈ P, 2 ^ (b * j) < p)
    (he : 4 * (∑ p ∈ P with 3 * C < p * L p, L p) ≤ C) :
    4 * (∑ p ∈ P, L p) ≤ 3 * C := by
  rw [Nat.mul_succ] at hp
  let T := P.filter fun p => ¬ 3 * C < p * L p
  have ht : T ⊆ P := filter_subset _ _
  have h := ordinary (b*j) b C L T (ht.trans hp) (fun p h => hl p (ht h))
    (fun _ h => le_of_not_gt (mem_filter.mp h).2)
  rw [mul_assoc] at h
  have h' := (Nat.mul_le_mul_right (∑ p ∈ T, L p) hj).trans (Nat.le_of_mul_le_mul_left h hb)
  rw [← sum_filter_add_sum_filter_not P (fun p => 3 * C < p * L p) L]
  change 4 * (_ + ∑ p ∈ T, L p) ≤ _
  omega

lemma survive (b d n j : ℕ) (hb : 0 < b) (hj : 24 ≤ j)
    (S : ℕ → Finset ℕ)
    (hs : ∀ r, S r = (Icc 1 (2 ^ (b*d))).filter fun i =>
      ∀ p ∈ Nat.primesLE (2 ^ (b*r)), ¬ p ∣ n + i)
    (he :
      let S := S j
      let P := (Nat.primesLE (2 ^ (b * (j + 1)))).filter fun p => 2 ^ (b * j) < p
      let L := fun p : ℕ => (S.filter fun i => p ∣ n + i).card
      4 * (∑ p ∈ P with 3 * S.card < p * L p, L p) ≤ S.card) :
    (S j).card ≤ 4 * (S (j+1)).card := by
  let T := S j
  let P := (Nat.primesLE (2 ^ (b * (j + 1)))).filter fun p => 2 ^ (b * j) < p
  let F := fun p : ℕ => T.filter fun i => p ∣ n + i
  have h := band b j T.card hb hj (fun p => (F p).card) P (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2) he
  have sub : T ⊆ S (j+1) ∪ P.biUnion F := by
    intro i hi
    have hi' : i ∈ S j := hi
    rw [hs] at hi'
    obtain ⟨hiK,hiS⟩ := mem_filter.mp hi'
    by_cases hit : i ∈ P.biUnion F
    · exact mem_union_right _ hit
    rw [hs (j+1)]
    refine mem_union_left _ (mem_filter.mpr ⟨hiK, ?_⟩)
    intro p hp hd
    by_cases hle : p ≤ 2 ^ (b*j)
    · exact hiS p (Nat.mem_primesLE.mpr ⟨hle,(Nat.mem_primesLE.mp hp).2⟩) hd
    exact hit (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,lt_of_not_ge hle⟩,
      mem_filter.mpr ⟨hi,hd⟩⟩)
  have hc : T.card ≤ (S (j+1)).card + ∑ p ∈ P, (F p).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  change T.card ≤ _
  omega

lemma iterate_sieve (b d : ℕ) (hb : 4 ^ d ≤ b)
    (S : ℕ → Finset ℕ)
    (start : 2 ^ (b*d) ≤ b ^ 2 * (S 24).card)
    (step : ∀ j : ℕ, 24 ≤ j → j + 1 < d →
      2 ^ (b*d) ≤ b ^ 3 * (S j).card →
      (S j).card ≤ 4 * (S (j+1)).card)
    (j : ℕ) (hj : 24 ≤ j) (hjd : j < d) :
    2 ^ (b*d) ≤ b ^ 2 * 4 ^ j * (S j).card := by
  induction j, hj using Nat.le_induction with
  | base =>
    exact start.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
  | succ j hj ih =>
    have h := ih (by omega)
    have hpow : 4 ^ j ≤ b := (Nat.pow_le_pow_right (by decide) (by omega : j ≤ d)).trans hb
    have dense : 2 ^ (b*d) ≤ b ^ 3 * (S j).card := by
      rw [show b ^ 3 = b ^ 2 * b by ring]
      exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
    rw [pow_succ 4 j, ← mul_assoc, mul_assoc _ 4]
    exact h.trans (Nat.mul_le_mul_left _ (step j hj hjd dense))

/-- The loss from rounding the interval length down to a power of
2^d is absorbed by leaving one full stage between the cutoff and K. -/
lemma fit (m d b k x : ℕ) (hm : 1 ≤ m) (hd : m < d) (hb : d*m ≤ b)
    (hk : k < 2 ^ ((b+1)*d)) (hx : x ^ m < k ^ (m-1)) :
    x ≤ 2 ^ (b * (d-1)) := by
  apply (Nat.pow_le_pow_iff_left (by omega : m ≠ 0)).mp
  refine hx.le.trans ((Nat.pow_le_pow_left hk.le _).trans ?_)
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hg := Nat.mul_le_mul_left b (show m+1 ≤ d from hd)
  have h1 : (b+1)*d*(m-1) + (b+1)*d = (b+1)*d*m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  have h2 : b*(d-1)*m + b*m = b*d*m := by
    rw [← Nat.add_mul, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos929_erdos_929_parts_ii_R1.H2 := by
  intro h1 h2 m hm
  let d := m + 96
  have hd : 96 ≤ d := by unfold d; omega
  obtain ⟨A,hA⟩ := h1 d hd
  obtain ⟨B,hB⟩ := h2 d hd
  let M := max (max A B) (max (4 ^ d) (d*m))
  refine ⟨2 ^ (M*d), ?_⟩
  intro k hk x hx n
  let b := Nat.log 2 k / d
  have hM : M ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    (Nat.le_log_of_pow_le (by decide) hk)
  unfold M at hM
  have hlarge : 4 ^ d ≤ b := by omega
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hlarge
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hklo : 2 ^ (b*d) ≤ k := (Nat.pow_le_pow_right (by decide)
    (Nat.div_mul_le_self (Nat.log 2 k) d)).trans (Nat.pow_log_le_self 2 hk0.ne')
  have hkhi : k < 2 ^ ((b+1)*d) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).trans_le
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega : 0 < d)
  have hcut := fit m d b k x hm (by unfold d; omega) (by omega) hkhi hx
  let S := fun r : ℕ => (Icc 1 (2 ^ (b*d))).filter fun i =>
    ∀ p ∈ Nat.primesLE (2 ^ (b*r)), ¬ p ∣ n + i
  have h := iterate_sieve b d hlarge S (hA b (by omega) n)
    (fun j hj hjd hden => survive b d n j hb hj S (fun _ => rfl) (hB b (by omega) n j hj hjd hden))
    (d-1) (by omega) (by omega)
  have hpos : 0 < (S (d-1)).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
    exact (by positivity : 0 < (2:ℕ) ^ (b*d)).not_ge h
  obtain ⟨i,hi⟩ := card_pos.mp hpos
  obtain ⟨hI,hp⟩ := mem_filter.mp hi
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hI
  exact ⟨i,hi1,hi2.trans hklo,fun p hpr hpx => hp p (Nat.mem_primesLE.mpr
    ⟨hpx.trans hcut,hpr⟩)⟩

end OMA.R_Erdos929_erdos_929_parts_ii_R1_H2_R1
