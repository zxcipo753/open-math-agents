import FormalConjectures.Wikipedia.Buchi

/-!
# Unconditional Mod-4 Divisibility (`4 ∣ a`) and Sign Split (`0 < a` vs. `a < 0`) for Büchi's Problem (`M = 5`, `R2`)

Unconditionally proves that any integer `a` such that `x^2 + a` and `(x + 1)^2 + a` are both
squares satisfies `4 ∣ a` (since squares are `0` or `1 (mod 4)` while `x^2` and `(x + 1)^2`
cover both residues `0` and `1 (mod 4)`), and splits `a ≠ 0` into `0 < a` (`H1`) and `a < 0` (`H2`).
-/

open Buchi

namespace OMA.R_Buchi_buchi_problem_M5_R2

private lemma sq_mod_four (k : ℤ) : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · left; rw [sq, Int.mul_emod, h]; decide
  · right; rw [sq, Int.mul_emod, h]; decide
  · left; rw [sq, Int.mul_emod, h]; decide
  · right; rw [sq, Int.mul_emod, h]; decide

private lemma four_dvd_of_consec_squares {x a : ℤ}
    (h0 : IsSquare (x ^ 2 + a)) (h1 : IsSquare ((x + 1) ^ 2 + a)) : (4 : ℤ) ∣ a := by
  rcases h0 with ⟨r, hr⟩
  rcases h1 with ⟨s, hs⟩
  have hr2 : x ^ 2 + a = r ^ 2 := hr.trans (sq r).symm
  have hs2 : (x + 1) ^ 2 + a = s ^ 2 := hs.trans (sq s).symm
  have hrm := sq_mod_four r
  have hsm := sq_mod_four s
  have hxm := sq_mod_four x
  have hx1m := sq_mod_four (x + 1)
  have hpar : (x ^ 2 % 4 = 0 ∧ (x + 1) ^ 2 % 4 = 1) ∨
      (x ^ 2 % 4 = 1 ∧ (x + 1) ^ 2 % 4 = 0) := by
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with h | h
    · left
      have h0' : x ^ 2 % 4 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
        subst ht; ring_nf; omega
      have h1' : (x + 1) ^ 2 % 4 = 1 := by
        obtain ⟨t, ht⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
        subst ht; ring_nf; omega
      exact ⟨h0', h1'⟩
    · right
      have h0' : x ^ 2 % 4 = 1 := by
        obtain ⟨t, ht⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
        subst ht; ring_nf; omega
      have h1' : (x + 1) ^ 2 % 4 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
        subst ht; ring_nf; omega
      exact ⟨h0', h1'⟩
  have ha0 : a % 4 = 0 := by omega
  exact Int.dvd_of_emod_eq_zero ha0

/-- Positive-shift Büchi `M = 5` problem (`0 < a`, `4 ∣ a`). -/
def H1 : Prop :=
  ∀ x a : ℤ, 0 < a → (4 : ℤ) ∣ a →
    (∀ n ∈ Finset.range 5, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → False

/-- Negative-shift Büchi `M = 5` problem (`a < 0`, `4 ∣ a`). -/
def H2 : Prop :=
  ∀ x a : ℤ, a < 0 → (4 : ℤ) ∣ a →
    (∀ n ∈ Finset.range 5, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → False

theorem main : H1 → H2 → type_of% @Buchi.buchi_problem_M5 := by
  intro h1 h2 x a hsq
  have h0 : IsSquare (x ^ 2 + a) := by simpa using hsq 0 (by decide)
  have h1s : IsSquare ((x + 1) ^ 2 + a) := by simpa using hsq 1 (by decide)
  have h4 : (4 : ℤ) ∣ a := four_dvd_of_consec_squares h0 h1s
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · exact False.elim (h2 x a hlt h4 hsq)
  · rfl
  · exact False.elim (h1 x a hgt h4 hsq)

end OMA.R_Buchi_buchi_problem_M5_R2
