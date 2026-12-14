import OMAReductions.R_Arxiv_1207_5099_conjecture_R1

/-!
# A residue sieve for even initial entries

Separate the odd sums divisible by three before estimating the prime
frequency. The lower bound on both entries excludes the two small primes.
-/

namespace OMA.R_Arxiv_1207_5099_conjecture_R1_H1_R1

open Arxiv.«1207.5099» Finset

/-- On arbitrarily long prefixes, at least a fifth of the odd sums are multiples of three. -/
def H1 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 0 →
    let s := fun i : ℕ => (step^[i]) (a, p)
    let u := fun i => (s i).1 + (s i).2
    Function.Injective s → ∀ N : ℕ, ∃ k ≥ N,
      let O := (range k).filter fun i => u i % 2 = 1
      O.card ≤ 5 * (O.filter fun i => 3 ∣ u i).card

/-- On the residue classes coprime to six, an eventual upper bound for the prime fraction. -/
def H2 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 0 →
    let s := fun i : ℕ => (step^[i]) (a, p)
    let u := fun i => (s i).1 + (s i).2
    Function.Injective s → ∃ N : ℕ, ∀ k ≥ N,
      let R := (range k).filter fun i => u i % 2 = 1 ∧ ¬ 3 ∣ u i
      4 * (R.filter fun i => (u i).Prime).card ≤ R.card

lemma large_entries (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    2 ≤ (step (x,y)).1 ∧ 2 ≤ (step (x,y)).2 := by
  refine ⟨hy, ?_⟩
  change 2 ≤ subprimePart (x+y)
  unfold subprimePart
  split_ifs with h hp
  · omega
  · omega
  have hd := Nat.mul_div_cancel' (Nat.minFac_dvd (x+y))
  have lt : (x+y).minFac < x+y := by
    refine lt_of_le_of_ne (Nat.minFac_le (by omega)) ?_
    intro eq
    have hprime := Nat.minFac_prime (show x+y ≠ 1 by omega)
    rw [eq] at hprime
    exact hp hprime
  by_contra! hq
  have := Nat.mul_le_mul_left (x+y).minFac (show (x+y) / (x+y).minFac ≤ 1 by omega)
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_1207_5099_conjecture_R1.H1 := by
  intro density sieve a p ha hap hp he s inj N
  let u := fun i => (s i).1 + (s i).2
  have big (i : ℕ) : 2 ≤ (s i).1 ∧ 2 ≤ (s i).2 := by
    induction i with
    | zero => exact ⟨show 2 ≤ a by omega, hp.two_le⟩
    | succ i ih =>
      unfold s
      rw [Function.iterate_succ_apply']
      exact large_entries _ _ ih.1 ih.2
  have residue (i : ℕ) (h : (u i).Prime) : u i % 2 = 1 ∧ ¬ 3 ∣ u i := by
    have h4 : 4 ≤ u i := Nat.add_le_add (big i).1 (big i).2
    exact ⟨h.eq_two_or_odd.resolve_left (by omega), fun hd => by
      rcases (Nat.dvd_prime h).mp hd with heq | heq <;> omega⟩
  obtain ⟨M, hM⟩ := sieve a p ha hap hp he inj
  obtain ⟨k,hk,hk'⟩ := density a p ha hap hp he inj (max N M)
  refine ⟨k, (le_max_left _ _).trans hk, ?_⟩
  let O := (range k).filter fun i => u i % 2 = 1
  let R := (range k).filter fun i => u i % 2 = 1 ∧ ¬ 3 ∣ u i
  let P := (range k).filter fun i => (u i).Prime
  have hr : R = O.filter (fun i => ¬ 3 ∣ u i) := by simp only [O,R,filter_filter]
  have hP : R.filter (fun i => (u i).Prime) = P := by
    ext i
    simp only [R,P,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,residue i h.2⟩,h.2⟩⟩
  have hc : O.filter (fun i => ¬ (u i).Prime) =
      (range k).filter (fun i => ¬ (u i).Prime ∧ u i % 2 = 1) := by
    simp only [O,filter_filter,and_comm]
  have ho : O.filter (fun i => (u i).Prime) = P := by
    ext i
    simp only [O,P,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(residue i h.2).1⟩,h.2⟩⟩
  have vr : 4 * (R.filter fun i => (u i).Prime).card ≤ R.card := hM k ((le_max_right _ _).trans hk)
  change O.card ≤ 5 * (O.filter fun i => 3 ∣ u i).card at hk'
  change 4 * P.card ≤ ((range k).filter (fun i => ¬ (u i).Prime ∧ u i % 2 = 1)).card
  rw [← hc]
  rw [hP,hr] at vr
  have eq := card_filter_add_card_filter_not (s := O) (fun i => (u i).Prime)
  rw [ho] at eq
  have := card_filter_add_card_filter_not (s := O) (fun i => 3 ∣ u i)
  omega

end OMA.R_Arxiv_1207_5099_conjecture_R1_H1_R1
