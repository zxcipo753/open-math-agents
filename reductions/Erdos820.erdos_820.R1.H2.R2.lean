import OMAReductions.R_Erdos820_erdos_820_R1

/-!
# Exact `N ≤ 1` Discharge (`n = 1`) and Dyadic Lower-Bound Split (`N = 2` vs. `N = 2^r`) for `Erdos820.erdos_820.R1.H2`

Unconditionally proves:
1. **`N ≤ 1` discharge**: `n = 1` satisfies `2 ^ 1 % p = 2 ≠ 1` for every prime `p ≥ 5`.
2. **Dyadic lower-bound dominance**: for every `N ≥ 3`, `N ≤ 2 ^ N` transfers any witness
   `n ≥ 2 ^ N` directly to `n ≥ N`.

Splits `OMA.R_Erdos820_erdos_820_R1.H2` cleanly into:
- `H1`: existence of at least one `n ≥ 2` with no prime `p ≥ 5` dividing `gcd(2^n - 1, 3^n - 1)`;
- `H2`: dyadic lower-bound witnesses `2 ^ r ≤ n` (`2 ≤ r`).
-/

namespace OMA.R_Erdos820_erdos_820_R1_H2_R2

/-- Existence of a witness `n ≥ 2` avoiding simultaneous `2^n ≡ 1` and `3^n ≡ 1 (mod p)` (`p ≥ 5`). -/
def H1 : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → 2 ^ n % p ≠ 1 ∨ 3 ^ n % p ≠ 1

/-- Dyadic lower-bound witnesses `2 ^ r ≤ n` (`2 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ n : ℕ, 2 ^ r ≤ n ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → 2 ^ n % p ≠ 1 ∨ 3 ^ n % p ≠ 1

theorem main : H1 → H2 → OMA.R_Erdos820_erdos_820_R1.H2 := by
  intro h2 hdyad N
  by_cases hN1 : N ≤ 1
  · refine ⟨1, hN1, le_rfl, fun p _ hp5 => Or.inl ?_⟩
    rw [pow_one, Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hN2 : N = 2
    · subst hN2
      obtain ⟨n, hn2, hcov⟩ := h2
      exact ⟨n, hn2, by omega, hcov⟩
    · obtain ⟨n, hn, hcov⟩ := hdyad N (by omega)
      have hle : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
      exact ⟨n, le_trans hle hn, by omega, hcov⟩

end OMA.R_Erdos820_erdos_820_R1_H2_R2
