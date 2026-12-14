import OMAReductions.R_Erdos17_erdos_17_R1_H2_R1
import Mathlib

/-!
# Terminal deficits from a family of prime translates

A short list of pronic shifts covers the initial deficits simultaneously.
For each larger deficit separately, bound the exceptional fraction among
the same candidates. A finite union estimate selects one endpoint without
requiring independence between different deficits.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private def pool (m : ℕ) : Finset ℕ :=
  (Ioc (2^(m^2)) (2^(m^2+1))).filter fun p =>
    ∀ j ≤ m, (p - j*(j+1)).Prime

private def miss (m t : ℕ) : Finset ℕ :=
  (pool m).filter fun p => m^6 < t ∧ Odd t ∧ ¬t.Prime ∧
    ¬ ∃ r ≤ t, r.Prime ∧ (p-(t-r)).Prime

private lemma selectPoint (S : Finset ℕ) (f : ℕ → Finset ℕ) (L : ℕ)
    (hs : S.Nonempty) (h : ∀ t < L, (L+1) * (f t).card ≤ S.card) :
    ∃ p ∈ S, ∀ t < L, p ∉ f t := by
  have bound : (L+1) * ((range L).biUnion f).card < (L+1) * S.card := by
    calc
      _ ≤ (L+1) * ∑ t ∈ range L, (f t).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ t ∈ range L, (L+1) * (f t).card := mul_sum _ _ _
      _ ≤ ∑ _t ∈ range L, S.card := sum_le_sum fun t ht => h t (mem_range.mp ht)
      _ = L * S.card := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (card_pos.mpr hs)
  by_contra! bad
  apply (not_le.mpr bound)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨t, ht, hpt⟩ := bad p hp
  exact mem_biUnion.mpr ⟨t, mem_range.mpr ht, hpt⟩

/-- Cover small odd composite deficits by a prime plus a pronic number. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ t : ℕ, 9 ≤ t → Odd t → ¬t.Prime → t ≤ m^6 →
    ∃ j ≤ m, ∃ r : ℕ, r.Prime ∧ t = j*(j+1) + r

/-- Simultaneous backward translates in a dyadic interval. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ m ≥ K, (pool m).Nonempty

/-- One deficit at a time, control the fraction of candidates that miss it. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, let L := Nat.sqrt (2^(m^2+1)) + 1
    ∀ t < L, (L+1) * (miss m t).card ≤ (pool m).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos17_erdos_17_R1_H2_R1.H2 := by
  rintro ⟨M, small⟩ large ⟨N, rare⟩ B
  obtain ⟨m, hm, hs⟩ := large (max B (max M N))
  obtain ⟨p, hp, safe⟩ := selectPoint (pool m) (miss m) _ hs (rare m (by omega))
  obtain ⟨hI, primes⟩ := mem_filter.mp hp
  obtain ⟨lo, hi⟩ := mem_Ioc.mp hI
  have hb : B ≤ p := by
    have hb' : B ≤ m := by omega
    have h := Nat.lt_two_pow_self (n := m^2)
    nlinarith
  refine ⟨p, hb, by simpa using primes 0 (Nat.zero_le _), ?_⟩
  intro t h9 ho hc ht
  by_cases h : t ≤ m^6
  · obtain ⟨j, hj, r, hr, eq⟩ := small m (by omega) t h9 ho hc h
    refine ⟨r, by omega, hr, ?_⟩
    rw [show t-r = j*(j+1) by omega]
    exact primes j hj
  · have hle := Nat.sqrt_le_sqrt ((Nat.sub_le p t).trans hi)
    by_contra bad
    exact safe t (by omega) (mem_filter.mpr ⟨hp, by omega, ho, hc, bad⟩)

end OMA.R_Erdos17_erdos_17_R1_H2_R1_H2_R1
