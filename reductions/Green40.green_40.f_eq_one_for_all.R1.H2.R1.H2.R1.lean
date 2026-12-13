import OMAReductions.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1

/-!
# Redundancy-Codimension Reformulation, Dyadic Precision Reduction, and `r = 3` vs. `r ≥ 4` Split for Binary Linear Covering Codes (`Green40.R1.H2.R1.H2`)

Unconditionally proves:
1. For every binary linear code `V : Submodule (ZMod 2) (𝔽₂ n)`,
   `Nat.card V = 2 ^ Module.finrank (ZMod 2) V` and `Module.finrank (ZMod 2) V ≤ n`, canceling
   `2 ^ dim V` from `k * (Nat.card V * |B_r(n)|) ≤ (k + 1) * 2 ^ n` to yield the exact
   codimension (redundancy) inequality
   `k * Nat.card (Green40.hammingBall n r) ≤ (k + 1) * 2 ^ (n - Module.finrank (ZMod 2) V)`.
2. Ratio monotonicity in `k` restricts `k ≥ 1` to dyadic scales `k = 2 ^ m`.

Splits `Green40.green_40.f_eq_one_for_all.R1.H2.R1.H2` cleanly into:
- `H1`: covering radius `r = 3` (first open covering radius for linear codes) in codimension form
  at dyadic scales `2 ^ m`;
- `H2`: covering radii `r ≥ 4` in codimension form at dyadic scales `2 ^ m`.
-/

namespace OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1_H2_R1

private lemma natCard_subspace_f2 {n : ℕ} (V : Submodule (ZMod 2) (𝔽₂ n)) :
    Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have h1 : Nat.card V = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) V :=
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
  rw [h1, Nat.card_eq_fintype_card, ZMod.card]

private lemma finrank_subspace_f2_le {n : ℕ} (V : Submodule (ZMod 2) (𝔽₂ n)) :
    Module.finrank (ZMod 2) V ≤ n := by
  have hle := Submodule.finrank_le V
  have htop : Module.finrank (ZMod 2) (𝔽₂ n) = n := by simp
  omega

private lemma ratio_mono {k₁ k₂ a b : ℕ} (hk : k₁ ≤ k₂) (hk2 : 0 < k₂)
    (h : k₂ * a ≤ (k₂ + 1) * b) : k₁ * a ≤ (k₁ + 1) * b := by
  have h1 : k₂ * (k₁ * a) ≤ k₂ * ((k₁ + 1) * b) := by
    have hmul : k₁ * (k₂ * a) ≤ k₁ * ((k₂ + 1) * b) := Nat.mul_le_mul_left k₁ h
    have h2 : k₁ * (k₂ + 1) ≤ k₂ * (k₁ + 1) := by nlinarith
    have h3 : k₁ * ((k₂ + 1) * b) ≤ (k₂ * (k₁ + 1)) * b := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right b h2
    have h4 : k₂ * (k₁ * a) = k₁ * (k₂ * a) := by ring
    have h5 : k₂ * ((k₁ + 1) * b) = (k₂ * (k₁ + 1)) * b := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h1 hk2

private lemma of_codim_bound {n r k : ℕ} {V : Submodule (ZMod 2) (𝔽₂ n)}
    (h : k * Nat.card (Green40.hammingBall n r) ≤
      (k + 1) * 2 ^ (n - Module.finrank (ZMod 2) V)) :
    k * (Nat.card V * Nat.card (Green40.hammingBall n r)) ≤ (k + 1) * 2 ^ n := by
  rw [natCard_subspace_f2 V]
  have hle : Module.finrank (ZMod 2) V ≤ n := finrank_subspace_f2_le V
  have hpow : 2 ^ n = 2 ^ Module.finrank (ZMod 2) V * 2 ^ (n - Module.finrank (ZMod 2) V) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  have hmul := Nat.mul_le_mul_left (2 ^ Module.finrank (ZMod 2) V) h
  calc k * (2 ^ Module.finrank (ZMod 2) V * Nat.card (Green40.hammingBall n r))
      = 2 ^ Module.finrank (ZMod 2) V * (k * Nat.card (Green40.hammingBall n r)) := by ring
    _ ≤ 2 ^ Module.finrank (ZMod 2) V * ((k + 1) * 2 ^ (n - Module.finrank (ZMod 2) V)) := hmul
    _ = (k + 1) * (2 ^ Module.finrank (ZMod 2) V * 2 ^ (n - Module.finrank (ZMod 2) V)) := by ring

/-- Covering radius `r = 3` in codimension form at dyadic precision `2 ^ m`. -/
def H1 : Prop :=
  ∀ m N : ℕ, ∃ (n : ℕ) (V : Submodule (ZMod 2) (𝔽₂ n)),
    N ≤ n ∧ Green40.IsCoveringSubspace n 3 V ∧
    2 ^ m * Nat.card (Green40.hammingBall n 3) ≤
      (2 ^ m + 1) * 2 ^ (n - Module.finrank (ZMod 2) V)

/-- Covering radii `r ≥ 4` in codimension form at dyadic precision `2 ^ m`. -/
def H2 : Prop :=
  ∀ r m N : ℕ, 4 ≤ r → ∃ (n : ℕ) (V : Submodule (ZMod 2) (𝔽₂ n)),
    N ≤ n ∧ Green40.IsCoveringSubspace n r V ∧
    2 ^ m * Nat.card (Green40.hammingBall n r) ≤
      (2 ^ m + 1) * 2 ^ (n - Module.finrank (ZMod 2) V)

theorem main : H1 → H2 → OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1.H2 := by
  intro h3 h4 r k N hr _hk
  have hkle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  by_cases hr3 : r = 3
  · subst hr3
    obtain ⟨n, V, hN, hcov, hbd⟩ := h3 k N
    exact ⟨n, V, hN, hcov, of_codim_bound (ratio_mono hkle hpow_pos hbd)⟩
  · obtain ⟨n, V, hN, hcov, hbd⟩ := h4 r k N (by omega)
    exact ⟨n, V, hN, hcov, of_codim_bound (ratio_mono hkle hpow_pos hbd)⟩

end OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1_H2_R1
