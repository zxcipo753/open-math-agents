import OMAStatements.S_opg_dividing_up_the_unrestricted_partitions

/-!
# Finite-Horizon Compactness Reduction for Newman's Signed Partition Conjecture (`R3`)

Unconditionally proves the finite-horizon locality lemma for `signedCoeff ε N`: for every
partition `p : Nat.Partition N` and every part `k ∈ p.parts`, both `k ≤ N` and
`p.parts.count k ≤ N`, so `signedCoeff ε N` depends only on `ε k m` for `k ≤ N` and `m ≤ N`.

Reduces `opg-dividing-up-the-unrestricted-partitions` to:
- `H1`: abstract compactness (König / Tychonoff principle) on `{1, -1}`-valued arrays `ℕ → ℕ → ℤ`
  for any locally finite predicate `P : ℕ → (ℕ → ℕ → ℤ) → Prop`,
- `H2`: finite-horizon Newman conjecture (for every `M : ℕ`, there exists a sign choice `ε` with
  `|signedCoeff ε N| ≤ 1` for all `N ≤ M`).
-/

namespace OMA.R_opg_dividing_up_the_unrestricted_partitions_R3

open OMA.S_opg_dividing_up_the_unrestricted_partitions

private lemma signedCoeff_congr {N : ℕ} {ε₁ ε₂ : ℕ → ℕ → ℤ}
    (h : ∀ k ≤ N, ∀ m ≤ N, ε₁ k m = ε₂ k m) :
    signedCoeff ε₁ N = signedCoeff ε₂ N := by
  unfold signedCoeff
  refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun k hk => ?_
  have hk_mem : k ∈ p.parts := Multiset.mem_toFinset.mp hk
  have hk_pos : 0 < k := p.parts_pos hk_mem
  have hk_le : k ≤ N := by
    have hle : k ≤ p.parts.sum := Multiset.le_sum_of_mem hk_mem
    rwa [p.parts_sum] at hle
  have hm_le : p.parts.count k ≤ N := by
    have hmul : p.parts.count k * k ≤ p.parts.sum := by
      have hsub : Multiset.replicate (p.parts.count k) k ≤ p.parts :=
        Multiset.le_iff_count.mpr fun a => by
          by_cases ha : a = k
          · subst ha; simp
          · simp [Multiset.count_replicate, Ne.symm ha]
      have hle2 : (Multiset.replicate (p.parts.count k) k).sum ≤ p.parts.sum := by
        obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
        calc
          (Multiset.replicate (p.parts.count k) k).sum
              ≤ (Multiset.replicate (p.parts.count k) k).sum + t.sum := Nat.le_add_right _ _
          _ = (Multiset.replicate (p.parts.count k) k + t).sum := (Multiset.sum_add _ _).symm
          _ = p.parts.sum := by rw [← ht]
      simpa [Multiset.sum_replicate, smul_eq_mul] using hle2
    rw [p.parts_sum] at hmul
    have h1 : p.parts.count k * 1 ≤ p.parts.count k * k :=
      Nat.mul_le_mul_left _ hk_pos
    omega
  exact h k hk_le (p.parts.count k) hm_le

/-- Compactness principle for `{1, -1}`-valued arrays under locally finite constraints. -/
def H1 : Prop :=
  ∀ P : ℕ → (ℕ → ℕ → ℤ) → Prop,
    (∀ N ε₁ ε₂, (∀ k ≤ N, ∀ m ≤ N, ε₁ k m = ε₂ k m) → (P N ε₁ ↔ P N ε₂)) →
    (∀ M : ℕ, ∃ ε : ℕ → ℕ → ℤ, (∀ k m, ε k m = 1 ∨ ε k m = -1) ∧ ∀ N ≤ M, P N ε) →
    ∃ ε : ℕ → ℕ → ℤ, (∀ k m, ε k m = 1 ∨ ε k m = -1) ∧ ∀ N : ℕ, P N ε

/-- Finite-horizon Newman conjecture: for every `M`, signs exist with `|signedCoeff ε N| ≤ 1` for `N ≤ M`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ ε : ℕ → ℕ → ℤ, (∀ k m, ε k m = 1 ∨ ε k m = -1) ∧
    ∀ N ≤ M, |signedCoeff ε N| ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_opg_dividing_up_the_unrestricted_partitions.main := by
  intro h1 h2
  refine h1 (fun N ε => |signedCoeff ε N| ≤ 1) ?_ h2
  intro N ε₁ ε₂ heq
  rw [signedCoeff_congr heq]

end OMA.R_opg_dividing_up_the_unrestricted_partitions_R3
