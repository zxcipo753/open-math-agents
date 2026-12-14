import OMAReductions.R_arxiv_2609_16392_R1

/-!
Separate the problem of controlling exponents at varying primes from
lifting a fixed diagonal system. The local index may vary freely. Only
the numerator and denominator in the power congruences must come from
a finite list. The list need not work at all primes.
-/

namespace OMA.R_arxiv_2609_16392_R1_H2_R1

open OMA.S_arxiv_2609_16392

/-- Simultaneous power congruences along infinitely many local zeros. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K),
    (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x)) →
    ∀ (d : ℕ) (c : Fin (d + 3) → R) (u : Fin (d + 3) → Rˣ),
      (∀ i, c i ≠ 0) → Function.Injective u → u 0 = 1 →
      HasZeroAtEveryPrime (recurrence c u) →
      ∃ S : Finset (ℤ × ℕ+), {p : Ideal R | p.IsPrime ∧ ∃ s ∈ S, ∃ n : ℤ,
        recurrence c u n ∈ p ∧ ∀ i,
          ((u i ^ n).val) ^ (s.2 : ℕ) - (u i ^ s.1).val ∈ p}.Infinite

/-- Specialization for a linear section of a product of radical equations.
The variables modulo each prime are independent of one another before
imposing the linear equation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K),
    (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    ∀ (m b : ℕ), 0 < b → ∀ c t : Fin m → R,
      {p : Ideal R | p.IsPrime ∧ ∃ x : Fin m → R, (∑ i, c i * x i) ∈ p ∧
        ∀ i, x i ^ b - t i ∈ p}.Infinite →
      ∃ y : Fin m → AlgebraicClosure K,
        (∀ i, y i ^ b = algebraMap K (AlgebraicClosure K) (t i : K)) ∧
        (∑ i, algebraMap K (AlgebraicClosure K) (c i : K) * y i) = 0

theorem main : H1 → H2 → OMA.R_arxiv_2609_16392_R1.H2 := by
  intro control lift K _ _ R hR hN d c u hc hu h0 hz
  obtain ⟨S, hinf⟩ := control K R hR hN d c u hc hu h0 hz
  let P := fun s : ℤ × ℕ+ => {p : Ideal R | p.IsPrime ∧ ∃ x : Fin (d+3) → R,
    (∑ i, c i * x i) ∈ p ∧ ∀ i, x i ^ (s.2 : ℕ) - (u i ^ s.1).val ∈ p}
  have hex : ∃ s ∈ S, (P s).Infinite := by
    by_contra! hf
    apply hinf
    apply (S.finite_toSet.biUnion (fun s hs => hf s hs)).subset
    rintro p ⟨hp, s, hs, n, hn, he⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hs, hp, fun i => (u i ^ n).val, hn, he⟩
  obtain ⟨⟨a,b⟩, _, hs⟩ := hex
  obtain ⟨y, hy, hsum⟩ := lift K R hR (d+3) b b.pos c (fun i => (u i ^ a).val) hs
  refine ⟨a, b, b.pos, y, fun _ => 1, ?_, fun _ => ⟨1, Nat.one_pos, pow_one _⟩, ?_⟩
  · intro i
    have hv := Units.val_zpow_eq_zpow_val (Units.map (R.subtype : R →* K) (u i)) a
    rw [← map_zpow] at hv
    exact (hy i).trans (congrArg (algebraMap K (AlgebraicClosure K)) hv)
  · simpa only [one_mul] using hsum

end OMA.R_arxiv_2609_16392_R1_H2_R1
