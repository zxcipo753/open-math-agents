import OMAReductions.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1_H2_R1

/-!
# Sign Symmetry (`n ↔ -n`), Exact Discharge of `|n| ≤ 6`, and Parity Split for `SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H2`

Unconditionally proves:
1. **Sign symmetry (`n ↔ -n`)**: both local solvability (`∀ m > 0, ∃ x y z : ZMod m, n = x^3 + y^3 + z^3`)
   and global solvability (`IsSumOfThreeCubes n`) are invariant under `n ↦ -n` (via `(x, y, z) ↦ (-x, -y, -z)`),
   reducing all `n : ℤ` to nonnegative `n : ℕ`.
2. **Exact discharge of `0 ≤ n ≤ 6`**:
   - `0 = 0^3 + 0^3 + 0^3`, `1 = 1^3 + 0^3 + 0^3`, `2 = 1^3 + 1^3 + 0^3`,
     `3 = 1^3 + 1^3 + 1^3`, `6 = 2^3 + (-1)^3 + (-1)^3`;
   - `4` and `5` are vacuously discharged because no `x, y, z : ZMod 9` satisfy
     `x^3 + y^3 + z^3 = 4` or `5` in `ZMod 9`.

Splits the remaining positive integers `7 ≤ n` cleanly by parity into:
- `H1`: even integers `8 ≤ n`, `Even n`;
- `H2`: odd integers `7 ≤ n`, `Odd n`.
-/

namespace OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1_H2_R1_H2_R1

private lemma local_neg {n : ℤ}
    (h : ∀ m : ℕ, 0 < m → ∃ x y z : ZMod m, (n : ZMod m) = x ^ 3 + y ^ 3 + z ^ 3) :
    ∀ m : ℕ, 0 < m → ∃ x y z : ZMod m, ((-n : ℤ) : ZMod m) = x ^ 3 + y ^ 3 + z ^ 3 := by
  intro m hm
  obtain ⟨x, y, z, hxyz⟩ := h m hm
  refine ⟨-x, -y, -z, ?_⟩
  rw [Int.cast_neg, hxyz]
  ring

private lemma global_neg {n : ℤ} (h : SumOfThreeCubes.IsSumOfThreeCubes (-n)) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨x, y, z, hxyz⟩ := h
  refine ⟨-x, -y, -z, ?_⟩
  linarith [show (-x) ^ 3 + (-y) ^ 3 + (-z) ^ 3 = -(x ^ 3 + y ^ 3 + z ^ 3) by ring]

private lemma not_local_four : ¬ ∃ x y z : ZMod 9, (4 : ZMod 9) = x ^ 3 + y ^ 3 + z ^ 3 := by
  decide

private lemma not_local_five : ¬ ∃ x y z : ZMod 9, (5 : ZMod 9) = x ^ 3 + y ^ 3 + z ^ 3 := by
  decide

private lemma discharge_le_six {k : ℕ} (hk : k ≤ 6)
    (hloc : ∀ m : ℕ, 0 < m → ∃ x y z : ZMod m, ((k : ℤ) : ZMod m) = x ^ 3 + y ^ 3 + z ^ 3) :
    SumOfThreeCubes.IsSumOfThreeCubes (k : ℤ) := by
  interval_cases k
  · exact ⟨0, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 0, by norm_num⟩
  · exact ⟨1, 1, 0, by norm_num⟩
  · exact ⟨1, 1, 1, by norm_num⟩
  · exact absurd (by simpa using hloc 9 (by omega)) not_local_four
  · exact absurd (by simpa using hloc 9 (by omega)) not_local_five
  · exact ⟨2, -1, -1, by norm_num⟩

/-- Even positive integers `8 ≤ n` satisfying the local cubic solubility criterion. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Even n →
    (∀ m : ℕ, 0 < m → ∃ x y z : ZMod m, ((n : ℤ) : ZMod m) = x ^ 3 + y ^ 3 + z ^ 3) →
    SumOfThreeCubes.IsSumOfThreeCubes (n : ℤ)

/-- Odd positive integers `7 ≤ n` satisfying the local cubic solubility criterion. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n →
    (∀ m : ℕ, 0 < m → ∃ x y z : ZMod m, ((n : ℤ) : ZMod m) = x ^ 3 + y ^ 3 + z ^ 3) →
    SumOfThreeCubes.IsSumOfThreeCubes (n : ℤ)

theorem main : H1 → H2 → OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1_H2_R1.H2 := by
  intro h1 h2 n hloc
  have nat_case : ∀ k : ℕ,
      (∀ m : ℕ, 0 < m → ∃ x y z : ZMod m, ((k : ℤ) : ZMod m) = x ^ 3 + y ^ 3 + z ^ 3) →
      SumOfThreeCubes.IsSumOfThreeCubes (k : ℤ) := by
    intro k hk
    by_cases hle : k ≤ 6
    · exact discharge_le_six hle hk
    · rcases Nat.even_or_odd k with hev | hodd
      · have h8 : 8 ≤ k := by
          obtain ⟨r, hr⟩ := hev
          omega
        exact h1 k h8 hev hk
      · exact h2 k (by omega) hodd hk
  rcases Int.natAbs_eq n with hn | hn
  · rw [hn] at hloc ⊢
    exact nat_case n.natAbs hloc
  · have hneg : -n = (n.natAbs : ℤ) := by omega
    apply global_neg
    rw [hneg]
    exact nat_case n.natAbs (by rw [← hneg]; exact local_neg hloc)

end OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1_H2_R1_H2_R1
