import OMAReductions.R_Erdos155_erdos_155_R1

/-!
# Monotonicity of `F`, Dyadic Shift Reduction (`k = 2^m`), and `k = 2` vs. `k ≥ 3` Split for `Erdos155.erdos_155.R1.H2`

Unconditionally proves that the maximum Sidon subset size `F N` on `{1, ..., N}` is monotone
(`a ≤ b → F a ≤ F b`), since every Sidon subset of `{1, ..., a}` is a Sidon subset of
`{1, ..., b}`. Consequently, for every `k ≥ 3`, `F (N + k) ≤ F (N + 2 ^ k)`, reducing all
shifts `k ≥ 3` to the dyadic shift hierarchy `k = 2 ^ m` (`2 ≤ m`).

Splits `Erdos155.erdos_155.R1.H2` cleanly into:
- `H1`: the first open shift `k = 2` (`∀ᶠ N in atTop, F (N + 2) ≤ F N + 1`);
- `H2`: dyadic shifts `k = 2 ^ m` (`2 ≤ m`: `4, 8, 16, ...`).
-/

namespace OMA.R_Erdos155_erdos_155_R1_H2_R2

open Filter Erdos155

private lemma F_mono {a b : ℕ} (h : a ≤ b) : F a ≤ F b := by
  classical
  refine Finset.sup_le fun B hB => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun x hx => ?_, hB.2⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hB.1 hx)
  exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 h⟩

/-- The first open Sidon shift `k = 2`: eventually `F (N + 2) ≤ F N + 1`. -/
def H1 : Prop :=
  ∀ᶠ N in atTop, F (N + 2) ≤ F N + 1

/-- Dyadic Sidon shifts `k = 2 ^ m` (`2 ≤ m`): eventually `F (N + 2 ^ m) ≤ F N + 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ᶠ N in atTop, F (N + 2 ^ m) ≤ F N + 1

theorem main : H1 → H2 → OMA.R_Erdos155_erdos_155_R1.H2 := by
  intro h2 hdyad k hk
  by_cases hk2 : k = 2
  · subst hk2
    exact h2
  · have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    filter_upwards [hdyad k (by omega)] with N hN
    exact le_trans (F_mono (Nat.add_le_add_left hle N)) hN

end OMA.R_Erdos155_erdos_155_R1_H2_R2
