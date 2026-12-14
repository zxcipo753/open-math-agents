import OMAReductions.R_Arxiv_1207_5099_conjecture_R1_H2_R1

/-!
# Smoothed counts on odd initial pairs

Summing the prefix counts assigns weight m-i to an event at index i-1.
Any strict deficit persisting from N onwards would accumulate at least
one unit per prefix and eventually exceed the entire initial contribution.
-/

namespace OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1_H1_R1

open Arxiv.«1207.5099» Finset

/-- Small triangular prime count along an unbounded sequence of cutoffs. -/
def H1 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 1 → 3 ≤ p → p % 4 = 1 →
    let s := fun i : ℕ => (step^[i]) (a,p)
    Function.Injective s → ∀ L : ℕ, ∃ m ≥ L,
      32 * (∑ k ∈ range m, ((range k).filter fun i => ((s i).1 + (s i).2).Prime).card)
        ≤ m^2

/-- A lower bound on the first moment of the odd composite counts. -/
def H2 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 1 → 3 ≤ p → p % 4 = 1 →
    let s := fun i : ℕ => (step^[i]) (a,p)
    Function.Injective s → ∃ L : ℕ, ∀ m ≥ L,
      m^2 ≤ 8 * (∑ k ∈ range m, ((range k).filter fun i =>
        ¬ ((s i).1 + (s i).2).Prime ∧ ((s i).1 + (s i).2) % 2 = 1).card)

lemma recover (P C : ℕ → ℕ) (N m : ℕ)
    (late : N + (∑ i ∈ range N, C i) < m)
    (balance : 4 * (∑ i ∈ range m, P i) ≤ ∑ i ∈ range m, C i) :
    ∃ k ≥ N, 4 * P k ≤ C k := by
  by_contra! h
  have tail : ∑ i ∈ range (m-N), (C (N+i) + 1) ≤
      ∑ i ∈ range (m-N), 4 * P (N+i) :=
    sum_le_sum fun i _ => h (N+i) (by omega)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, ← mul_sum] at tail
  have e : N + (m-N) = m := by omega
  have p := sum_range_add P N (m-N)
  have c := sum_range_add C N (m-N)
  rw [e] at p c
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1.H1 := by
  intro primes composites a p ha hap hp ho h3 h4 s inj N
  let P := fun k => ((range k).filter fun i => ((s i).1 + (s i).2).Prime).card
  let C := fun k => ((range k).filter fun i =>
    ¬ ((s i).1 + (s i).2).Prime ∧ ((s i).1 + (s i).2) % 2 = 1).card
  obtain ⟨L, lo⟩ := composites a p ha hap hp ho h3 h4 inj
  obtain ⟨m, hm, hi⟩ := primes a p ha hap hp ho h3 h4 inj
    (max L (N + (∑ i ∈ range N, C i) + 1))
  refine recover P C N m (by omega) ?_
  have low : m^2 ≤ 8 * (∑ i ∈ range m, C i) := lo m (by omega)
  change 32 * (∑ i ∈ range m, P i) ≤ m^2 at hi
  omega

end OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1_H1_R1
