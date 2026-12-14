import FormalConjectures.Other.SmarandacheWellinPrime

/-!
# Von Mangoldt Sum Decomposition for Smarandache–Wellin Primes

Reduces `{n : ℕ | (a n).Prime}.Infinite` into two distinct arithmetic hypotheses on the
Smarandache–Wellin sequence `a`:
- `H1`: the partial von Mangoldt sums `∑_{n < N} vonMangoldt (a n)` are unbounded,
- `H2`: the contribution of proper prime powers `a n = p^k` (`k ≥ 2`) to
  `∑_{n < N} vonMangoldt (a n)` is uniformly bounded.
-/

open ArithmeticFunction SmarandacheWellinPrime

namespace OMA.R_SmarandacheWellinPrime_conjecture_R1

/-- Unboundedness of the von Mangoldt sum along the Smarandache–Wellin sequence. -/
def H1 : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, B < ∑ n ∈ Finset.range N, vonMangoldt (a n)

/-- Uniform boundedness of the proper prime-power contribution to `∑_{n < N} vonMangoldt (a n)`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ n ∈ (Finset.range N).filter (fun n => ¬ (a n).Prime), vonMangoldt (a n)) ≤ C

theorem main : H1 → H2 → type_of% @SmarandacheWellinPrime.conjecture := by
  rintro h1 ⟨C, hC⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  let B : ℝ := (∑ n ∈ Finset.range (M + 1), vonMangoldt (a n)) + C
  obtain ⟨N, hN⟩ := h1 B
  have hsplit : ∑ n ∈ Finset.range N, vonMangoldt (a n) =
      (∑ n ∈ (Finset.range N).filter (fun n => (a n).Prime), vonMangoldt (a n)) +
      (∑ n ∈ (Finset.range N).filter (fun n => ¬ (a n).Prime), vonMangoldt (a n)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => (a n).Prime) _).symm
  have hsub : (Finset.range N).filter (fun n => (a n).Prime) ⊆ Finset.range (M + 1) := by
    intro n hn
    rw [Finset.mem_range]
    have hp : (a n).Prime := (Finset.mem_filter.mp hn).2
    exact Nat.lt_succ_of_le (hM hp)
  have hprime_le : ∑ n ∈ (Finset.range N).filter (fun n => (a n).Prime), vonMangoldt (a n) ≤
      ∑ n ∈ Finset.range (M + 1), vonMangoldt (a n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
  have hnonprime_le := hC N
  linarith

end OMA.R_SmarandacheWellinPrime_conjecture_R1
