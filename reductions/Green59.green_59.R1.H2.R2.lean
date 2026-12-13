import OMAReductions.R_Green59_green_59_R1

/-!
# Exact `j = 1` and `n = 2` Discharges, Dyadic Smoothness Reduction (`j = 2^k`), and Parity Split for `Green59.green_59.R1.H2`

Unconditionally proves:
1. Base exponent `j = 1`: for every `N` and every `n ∈ Finset.Icc 2 N`, taking `a = 1`, `b = n - 1`
   gives `a + b = n` with all prime factors `p ≤ n - 1 ≤ N`, discharging `j = 1` completely.
2. `n = 2`: `1 + 1 = 2` has empty prime-factor sets, discharging `n = 2` for every `j` and `N`.
3. Monotonicity in `j`: since `p ≥ 2` for every prime factor, `p ^ (2 ^ j) ≤ N` implies `p ^ j ≤ N`,
   restricting all `j ≥ 2` to dyadic smoothness exponents `j = 2 ^ k` (`1 ≤ k`).

Splits the remaining `3 ≤ n ≤ N` dyadic smooth-sum problem cleanly by parity of `n` into:
- `H1`: even targets `Even n` (`4 ≤ n ≤ N`, dyadic smoothness `p ^ (2 ^ k) ≤ N`);
- `H2`: odd targets `Odd n` (`3 ≤ n ≤ N`, dyadic smoothness `p ^ (2 ^ k) ≤ N`).
-/

namespace OMA.R_Green59_green_59_R1_H2_R2

open Filter

private lemma j_one_discharge (N : ℕ) :
    ∀ n ∈ Finset.Icc 2 N, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      (∀ p ∈ a.primeFactors, p ^ 1 ≤ N) ∧ (∀ p ∈ b.primeFactors, p ^ 1 ≤ N) := by
  intro n hn
  obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
  refine ⟨1, n - 1, by omega, by omega, by omega, ?_, ?_⟩
  · intro p hp
    simp at hp
  · intro p hp
    have hdvd : p ∣ n - 1 := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
    simp only [pow_one]
    omega

/-- Even targets `Even n` (`4 ≤ n ≤ N`) at dyadic smoothness exponents `2 ^ k` (`1 ≤ k`). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 4 N, Even n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      (∀ p ∈ a.primeFactors, p ^ (2 ^ k) ≤ N) ∧
      (∀ p ∈ b.primeFactors, p ^ (2 ^ k) ≤ N)

/-- Odd targets `Odd n` (`3 ≤ n ≤ N`) at dyadic smoothness exponents `2 ^ k` (`1 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 3 N, Odd n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      (∀ p ∈ a.primeFactors, p ^ (2 ^ k) ≤ N) ∧
      (∀ p ∈ b.primeFactors, p ^ (2 ^ k) ≤ N)

theorem main : H1 → H2 → OMA.R_Green59_green_59_R1.H2 := by
  intro hev hodd j hj
  by_cases hj1 : j = 1
  · subst hj1
    exact Eventually.of_forall j_one_discharge
  · have hle : j ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
    filter_upwards [hev j hj, hodd j hj] with N hE hO n hn
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    by_cases h2 : n = 2
    · subst h2
      refine ⟨1, 1, by omega, by omega, rfl, ?_, ?_⟩ <;> (intro p hp; simp at hp)
    · have hmono : ∀ {m : ℕ}, (∀ p ∈ m.primeFactors, p ^ (2 ^ j) ≤ N) →
          ∀ p ∈ m.primeFactors, p ^ j ≤ N := fun hm p hp =>
        le_trans (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos hle) (hm p hp)
      rcases Nat.even_or_odd n with hn_ev | hn_odd
      · have hn4 : 4 ≤ n := by
          obtain ⟨r, hr⟩ := hn_ev
          omega
        obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := hE n (Finset.mem_Icc.mpr ⟨hn4, hnN⟩) hn_ev
        exact ⟨a, b, ha, hb, hab, hmono hpa, hmono hpb⟩
      · obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := hO n (Finset.mem_Icc.mpr ⟨by omega, hnN⟩) hn_odd
        exact ⟨a, b, ha, hb, hab, hmono hpa, hmono hpb⟩

end OMA.R_Green59_green_59_R1_H2_R2
