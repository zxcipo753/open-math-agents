import OMAStatements.S_erdos_879

/-!
# Smooth Pairwise-Coprime Packing Reduction for Erdős Problem 879

Separates the pairwise-coprime maximization `G(n)` at smoothness cutoff `B = ⌊n^{(1+ε)/2}⌋`
into two components:
- `H1`: existence of a `B`-smooth pairwise-coprime subset `C ⊆ {1, …, n}` with sum
  `> n π(⌊√n⌋) - (1/2) n^{1+ε}`,
- `H2`: prime-sum quadratic upper bound `∑_{p ≤ m} p ≤ (1/2) m^2` for sufficiently large `m`.

In `main`, adjoining all primes `p ∈ (B, n)` to `C` yields a valid admissible subset of
`{1, …, n}` bounding `G(n)` from below.
-/

open Filter OMA.S_erdos_879

namespace OMA.R_erdos_879_R1

private lemma admissible_set_bddAbove (n : ℕ) :
    BddAbove {s : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
      ∑ a ∈ S, a = s} := by
  refine ⟨∑ a ∈ Finset.Icc 1 n, a, ?_⟩
  rintro s ⟨S, hS, -, rfl⟩
  exact Finset.sum_le_sum_of_subset hS

private lemma smooth_plus_primes_le_G (n B : ℕ) (C : Finset ℕ)
    (hCsub : C ⊆ Finset.Icc 1 n) (hCcop : (C : Set ℕ).Pairwise Nat.Coprime)
    (hCsmooth : ∀ a ∈ C, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ B) :
    (∑ a ∈ C, a) + (∑ p ∈ (Finset.range n).filter Nat.Prime, p) ≤
      G n + ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, p := by
  let P := (Finset.range n).filter Nat.Prime
  let Phi := P.filter (fun p => B < p)
  let Plo := P.filter (fun p => ¬ B < p)
  have hdisj : Disjoint C Phi := by
    rw [Finset.disjoint_left]
    intro a ha haP
    have hp : a.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp haP).1).2
    have hgt : B < a := (Finset.mem_filter.mp haP).2
    have hle : a ≤ B := hCsmooth a ha a hp dvd_rfl
    omega
  have hSsub : C ∪ Phi ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxC | hxP
    · exact hCsub hxC
    · have hx1 := Finset.mem_filter.mp (Finset.mem_filter.mp hxP).1
      rw [Finset.mem_Icc]
      exact ⟨hx1.2.one_lt.le, Nat.le_of_lt (Finset.mem_range.mp hx1.1)⟩
  have hScop : ((C ∪ Phi : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hxC | hxP <;> rcases hy with hyC | hyP
    · exact hCcop hxC hyC hxy
    · have hp : y.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hyP).1).2
      have hgt : B < y := (Finset.mem_filter.mp hyP).2
      have hndvd : ¬ y ∣ x := fun hd => by linarith [hCsmooth x hxC y hp hd]
      exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
    · have hp : x.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hxP).1).2
      have hgt : B < x := (Finset.mem_filter.mp hxP).2
      have hndvd : ¬ x ∣ y := fun hd => by linarith [hCsmooth y hyC x hp hd]
      exact hp.coprime_iff_not_dvd.mpr hndvd
    · have hpx : x.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hxP).1).2
      have hpy : y.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hyP).1).2
      exact (Nat.coprime_primes hpx hpy).mpr hxy
  have hleG : ∑ a ∈ C ∪ Phi, a ≤ G n :=
    le_csSup (admissible_set_bddAbove n) ⟨C ∪ Phi, hSsub, hScop, rfl⟩
  have hsum_union : ∑ a ∈ C ∪ Phi, a = (∑ a ∈ C, a) + ∑ p ∈ Phi, p :=
    Finset.sum_union hdisj
  have hPsplit : ∑ p ∈ P, p = (∑ p ∈ Phi, p) + ∑ p ∈ Plo, p :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => B < p) _).symm
  have hPlo_sub : Plo ⊆ (Finset.Icc 1 B).filter Nat.Prime := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.1
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp2.2.one_lt.le, Nat.not_lt.mp hp1.2⟩, hp2.2⟩
  have hPlo_le : ∑ p ∈ Plo, p ≤ ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, p :=
    Finset.sum_le_sum_of_subset hPlo_sub
  dsimp only [P] at hPsplit
  omega

/-- Existence of a `⌊n^{(1+ε)/2}⌋`-smooth pairwise-coprime subset `C ⊆ {1, …, n}` with sum
exceeding `n π(⌊√n⌋) - (1/2) n^{1+ε}`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset ℕ, C ⊆ Finset.Icc 1 n ∧ (C : Set ℕ).Pairwise Nat.Coprime ∧
      (∀ a ∈ C, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ Nat.floor ((n : ℝ) ^ ((1 + ε) / 2))) ∧
      (n : ℝ) * (Nat.primeCounting (Nat.sqrt n) : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) <
        ((∑ a ∈ C, a : ℕ) : ℝ)

/-- Prime-sum quadratic upper bound `∑_{p ≤ m} p ≤ (1/2) m^2` for sufficiently large `m`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (p : ℝ)) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_erdos_879.main := by
  intro h1 h2 ε hε
  have h1ε := h1 ε hε
  have htend : Tendsto (fun n : ℕ => Nat.floor ((n : ℝ) ^ ((1 + ε) / 2))) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 + ε) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    exact tendsto_nat_floor_atTop.comp hpow
  have h2n := htend.eventually h2
  filter_upwards [h1ε, h2n, eventually_ge_atTop 1] with n ⟨C, hCsub, hCcop, hCsmooth, hCsum⟩ hn2 hn_ge
  set B : ℕ := Nat.floor ((n : ℝ) ^ ((1 + ε) / 2))
  have hG := smooth_plus_primes_le_G n B C hCsub hCcop hCsmooth
  have hG_real : ((∑ a ∈ C, a : ℕ) : ℝ) +
      (∑ p ∈ (Finset.range n).filter Nat.Prime, (p : ℝ)) ≤
      (G n : ℝ) + ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (p : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hG
    simpa only [Nat.cast_add, Nat.cast_sum] using h
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hB_le : (B : ℝ) ≤ (n : ℝ) ^ ((1 + ε) / 2) :=
    Nat.floor_le (Real.rpow_nonneg hn_nonneg _)
  have hB_sq : ((B : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 + ε) := by
    calc (B : ℝ) ^ 2
        ≤ ((n : ℝ) ^ ((1 + ε) / 2)) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (((1 + ε) / 2) * (2 : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
      _ = (n : ℝ) ^ (1 + ε) := by
          congr 1; ring
  have hH : (H n : ℝ) =
      (∑ p ∈ (Finset.range n).filter Nat.Prime, (p : ℝ)) +
      (n : ℝ) * (Nat.primeCounting (Nat.sqrt n) : ℝ) := by
    simp only [H, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  linarith

end OMA.R_erdos_879_R1
