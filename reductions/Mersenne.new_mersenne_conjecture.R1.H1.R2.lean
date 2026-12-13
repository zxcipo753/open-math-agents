import OMAReductions.R_Mersenne_new_mersenne_conjecture_R1

/-!
# Small-Prime Discharges (`p ∈ {3, 5, 7, 11, 13}`) and Mod-4 Special-Form Collapse for the New Mersenne Conjecture (`R1.H1`)

Unconditionally proves:
1. All odd primes `p < 17` (`p ∈ {3, 5, 7, 11, 13}`) satisfy `NewMersenneConjectureStatement p`:
   `3, 5, 7, 13` satisfy all three properties simultaneously, while `11` satisfies neither
   `(mersenne 11).Prime` (`2047 = 23 * 89`) nor `Nat.IsSpecialForm 11`.
2. For every prime `17 ≤ p`, `Nat.IsSpecialForm p` collapses modulo `4` from four forms to two:
   - if `p % 4 = 1`, then `p.IsSpecialForm ↔ ∃ k, p = 2 ^ k + 1 ∨ p = 4 ^ k - 3`;
   - if `p % 4 = 3`, then `p.IsSpecialForm ↔ ∃ k, p = 2 ^ k - 1 ∨ p = 4 ^ k + 3`.

Splits `Mersenne.new_mersenne_conjecture.R1.H1` cleanly along `p % 4 ∈ {1, 3}` with the collapsed
two-form characterizations into `H1` (`p % 4 = 1`, `17 ≤ p`) and `H2` (`p % 4 = 3`, `17 ≤ p`).
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_R1_H1_R2

open Mersenne

private lemma specialForm_iff_mod4_one {p : ℕ} (hp13 : 13 ≤ p) (hmod : p % 4 = 1) :
    p.IsSpecialForm ↔ ∃ k : ℕ, p = 2 ^ k + 1 ∨ p = 4 ^ k - 3 := by
  constructor
  · rintro ⟨k, h1 | h2 | h3 | h4⟩
    · exact ⟨k, Or.inl h1⟩
    · exfalso
      match k with
      | 0 => omega
      | 1 => omega
      | m + 2 =>
        have h4d : 4 ∣ 2 ^ (m + 2) := ⟨2 ^ m, by rw [pow_add]; ring⟩
        obtain ⟨q, hq⟩ := h4d
        have hge : 4 ≤ 2 ^ (m + 2) := by
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
        omega
    · exfalso
      match k with
      | 0 => omega
      | m + 1 =>
        have h4d : 4 ∣ 4 ^ (m + 1) := ⟨4 ^ m, by rw [pow_succ]; ring⟩
        obtain ⟨q, hq⟩ := h4d
        omega
    · exact ⟨k, Or.inr h4⟩
  · rintro ⟨k, h1 | h4⟩
    · exact ⟨k, Or.inl h1⟩
    · exact ⟨k, Or.inr (Or.inr (Or.inr h4))⟩

private lemma specialForm_iff_mod4_three {p : ℕ} (hp13 : 13 ≤ p) (hmod : p % 4 = 3) :
    p.IsSpecialForm ↔ ∃ k : ℕ, p = 2 ^ k - 1 ∨ p = 4 ^ k + 3 := by
  constructor
  · rintro ⟨k, h1 | h2 | h3 | h4⟩
    · exfalso
      match k with
      | 0 => omega
      | 1 => omega
      | m + 2 =>
        have h4d : 4 ∣ 2 ^ (m + 2) := ⟨2 ^ m, by rw [pow_add]; ring⟩
        obtain ⟨q, hq⟩ := h4d
        omega
    · exact ⟨k, Or.inl h2⟩
    · exact ⟨k, Or.inr h3⟩
    · exfalso
      match k with
      | 0 => omega
      | m + 1 =>
        have h4d : 4 ∣ 4 ^ (m + 1) := ⟨4 ^ m, by rw [pow_succ]; ring⟩
        obtain ⟨q, hq⟩ := h4d
        have hge : 4 ≤ 4 ^ (m + 1) := by
          have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
          omega
        omega
  · rintro ⟨k, h2 | h3⟩
    · exact ⟨k, Or.inr (Or.inl h2)⟩
    · exact ⟨k, Or.inr (Or.inr (Or.inl h3))⟩

private lemma not_specialForm_eleven : ¬ Nat.IsSpecialForm 11 := by
  rintro ⟨k, h1 | h2 | h3 | h4⟩
  · have hlt : k < 4 := by
      by_contra hge
      have h16 : 16 ≤ 2 ^ k := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    match k, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ => omega
  · have hlt : k < 4 := by
      by_contra hge
      have h16 : 16 ≤ 2 ^ k := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    match k, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ => omega
  · have hlt : k < 2 := by
      by_contra hge
      have h16 : 16 ≤ 4 ^ k := by
        calc 16 = 4 ^ 2 := by decide
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    match k, hlt with
    | 0, _ | 1, _ => omega
  · have hlt : k < 2 := by
      by_contra hge
      have h16 : 16 ≤ 4 ^ k := by
        calc 16 = 4 ^ 2 := by decide
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    match k, hlt with
    | 0, _ | 1, _ => omega

private lemma nmc_three : NewMersenneConjectureStatement 3 :=
  ⟨fun _ => ⟨1, Or.inl (by decide)⟩,
   fun _ => ⟨by decide, by decide⟩,
   fun _ => by decide⟩

private lemma nmc_five : NewMersenneConjectureStatement 5 :=
  ⟨fun _ => ⟨2, Or.inl (by decide)⟩,
   fun _ => ⟨by decide, by decide⟩,
   fun _ => by decide⟩

private lemma nmc_seven : NewMersenneConjectureStatement 7 :=
  ⟨fun _ => ⟨3, Or.inr (Or.inl (by decide))⟩,
   fun _ => ⟨by decide, by decide⟩,
   fun _ => by decide⟩

private lemma nmc_eleven : NewMersenneConjectureStatement 11 := by
  have hm : ¬ (mersenne 11).Prime := by
    have hEq : mersenne 11 = 23 * 89 := by norm_num [mersenne]
    rw [hEq]
    exact Nat.not_prime_mul (by decide) (by decide)
  have hs : ¬ Nat.IsSpecialForm 11 := not_specialForm_eleven
  exact ⟨fun h => absurd h.1 hm, fun h => absurd h.1 hm, fun h => absurd h.2 hs⟩

private lemma odd_prime_lt_13 : ∀ p ∈ Finset.range 13, p.Prime → p % 2 = 1 →
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  decide

/-- Primes `13 ≤ p` with `p ≡ 1 (mod 4)` and collapsed two-form special condition
`p = 2 ^ k + 1 ∨ p = 4 ^ k - 3`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 13 ≤ p → p % 4 = 1 →
    let S := ∃ k : ℕ, p = 2 ^ k + 1 ∨ p = 4 ^ k - 3
    ((mersenne p).Prime ∧ p.GivesWagstaffPrime → S) ∧
    ((mersenne p).Prime ∧ S → p.GivesWagstaffPrime) ∧
    (p.GivesWagstaffPrime ∧ S → (mersenne p).Prime)

/-- Primes `13 ≤ p` with `p ≡ 3 (mod 4)` and collapsed two-form special condition
`p = 2 ^ k - 1 ∨ p = 4 ^ k + 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 ≤ p → p % 4 = 3 →
    let S := ∃ k : ℕ, p = 2 ^ k - 1 ∨ p = 4 ^ k + 3
    ((mersenne p).Prime ∧ p.GivesWagstaffPrime → S) ∧
    ((mersenne p).Prime ∧ S → p.GivesWagstaffPrime) ∧
    (p.GivesWagstaffPrime ∧ S → (mersenne p).Prime)

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_R1.H1 := by
  intro h1 h2 p hp hodd
  by_cases h13 : 13 ≤ p
  · have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · have hiff := specialForm_iff_mod4_one h13 hm1
      obtain ⟨a, b, c⟩ := h1 p hp h13 hm1
      exact ⟨fun h => hiff.mpr (a h),
             fun h => b ⟨h.1, hiff.mp h.2⟩,
             fun h => c ⟨h.1, hiff.mp h.2⟩⟩
    · have hiff := specialForm_iff_mod4_three h13 hm3
      obtain ⟨a, b, c⟩ := h2 p hp h13 hm3
      exact ⟨fun h => hiff.mpr (a h),
             fun h => b ⟨h.1, hiff.mp h.2⟩,
             fun h => c ⟨h.1, hiff.mp h.2⟩⟩
  · have hcases := odd_prime_lt_13 p (Finset.mem_range.mpr (by omega)) hp (Nat.odd_iff.mp hodd)
    rcases hcases with rfl | rfl | rfl | rfl
    · exact nmc_three
    · exact nmc_five
    · exact nmc_seven
    · exact nmc_eleven

end OMA.R_Mersenne_new_mersenne_conjecture_R1_H1_R2
