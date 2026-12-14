import OMAReductions.R_Erdos383_erdos_383_R1

/-!
# Dyadic Shift-Count (`k = 2^r`) and Lower-Bound (`2^m ≤ p`) Reduction for `Erdos383.erdos_383.R1.H2`

Unconditionally proves monotonicity in both `k` (`k₁ ≤ k₂ → Icc 1 k₁ ⊆ Icc 1 k₂`) and `N`
(`N ≤ 2 ^ N`), splitting `OMA.R_Erdos383_erdos_383_R1.H2` cleanly into:
- `H1`: single quadratic shift `k = 1` (`p ^ 2 + 1` is `p`-smooth) for all dyadic `2 ^ m ≤ p`;
- `H2`: dyadic multi-shift smoothness `k = 2 ^ r` (`1 ≤ r`) for all dyadic `2 ^ m ≤ p`.
-/

namespace OMA.R_Erdos383_erdos_383_R1_H2_R2

/-- Single quadratic shift (`k = 1`, `p ^ 2 + 1` is `p`-smooth) for all dyadic lower bounds `2 ^ m`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ p : ℕ, 2 ^ m ≤ p ∧ p.Prime ∧
    ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + 1 → q ≤ p

/-- Dyadic multi-shift smoothness (`k = 2 ^ r`, `1 ≤ r`) for all dyadic lower bounds `2 ^ m`. -/
def H2 : Prop :=
  ∀ r m : ℕ, 1 ≤ r → ∃ p : ℕ, 2 ^ m ≤ p ∧ p.Prime ∧
    ∀ i ∈ Finset.Icc 1 (2 ^ r), ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i → q ≤ p

theorem main : H1 → H2 → OMA.R_Erdos383_erdos_383_R1.H2 := by
  intro h1 hdyad k hk N
  have hNle : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨p, hpN, hprime, hsm⟩ := h1 N
    refine ⟨p, le_trans hNle hpN, hprime, fun i hi q hq hdvd => ?_⟩
    have hi1 : i = 1 := by
      have := Finset.mem_Icc.mp hi
      omega
    subst hi1
    exact hsm q hq hdvd
  · obtain ⟨p, hpN, hprime, hsm⟩ := hdyad k N (by omega)
    have hkle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨p, le_trans hNle hpN, hprime, fun i hi q hq hdvd => ?_⟩
    have hi' : i ∈ Finset.Icc 1 (2 ^ k) := by
      have := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 hkle⟩
    exact hsm i hi' q hq hdvd

end OMA.R_Erdos383_erdos_383_R1_H2_R2
