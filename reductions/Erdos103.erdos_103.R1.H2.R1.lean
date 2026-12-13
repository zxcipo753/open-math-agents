import OMAReductions.R_Erdos103_erdos_103_R1

/-!
# Zero-Multiplicity Discharge, Dyadic Restriction (`2^k`), and Existence vs. Multiplicity Split for `Erdos103.erdos_103.R1.H2`

Unconditionally proves:
1. `m = 0`: discharged vacuously via `Fin.elim0` for all `n ≥ 0`.
2. Monotonicity in `m`: restricting a family `A : Fin m₂ → Finset ℝ²` along `Fin.castLE hle`
   preserves both `IsMinimiser n` and pairwise incongruence, reducing all `m ≥ 2` to dyadic
   multiplicities `2 ^ k` (`1 ≤ k`).

Splits `Erdos103.erdos_103.R1.H2` cleanly into:
- `H1`: existence of at least one diameter-minimising separated `n`-point configuration (`m = 1`);
- `H2`: dyadic incongruent multiplicity (`1 ≤ k`, `2 ^ k` pairwise incongruent minimisers).
-/

namespace OMA.R_Erdos103_erdos_103_R1_H2_R1

/-- Existence of at least one diameter-minimising separated `n`-point configuration (`m = 1`). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), Erdos103.IsMinimiser n A

/-- Dyadic multiplicity (`1 ≤ k`): `2 ^ k` pairwise incongruent diameter-minimising separated
`n`-point configurations for all sufficiently large `n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ A : Fin (2 ^ k) → Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Erdos103.IsMinimiser n (A i)) ∧
      ∀ i j, i ≠ j → ¬ Erdos103.Congruent (A i) (A j)

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_R1.H2 := by
  intro h1 h2 m
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, fun _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  · by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨N, hN⟩ := h1
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨A, hA⟩ := hN n hn
      exact ⟨fun _ => A, fun _ => hA, fun i j hij =>
        absurd (Subsingleton.elim i j) hij⟩
    · obtain ⟨N, hN⟩ := h2 m (by omega)
      have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨A, hmin, hincong⟩ := hN n hn
      refine ⟨fun i => A (Fin.castLE hle i), fun i => hmin _, fun i j hij => ?_⟩
      exact hincong _ _ (fun h => hij (Fin.castLE_injective hle h))

end OMA.R_Erdos103_erdos_103_R1_H2_R1
