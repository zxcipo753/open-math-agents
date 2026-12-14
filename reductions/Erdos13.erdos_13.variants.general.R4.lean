import FormalConjectures.ErdosProblems.«13»

/-!
# Reduction for Erdős Problem 13 (General r-Summand Variant)

We unconditionally prove the base cases `r = 0` and `r = 1`:
* For `r = 0`, the empty sum is `0` and every `a` divides `0`, forcing `A = ∅`.
* For `r = 1`, `A` is primitive (no `a < b` with `a ∣ b`); mapping each `a ∈ A` to its
  odd part `a / 2 ^ (padicValNat 2 a)` yields an injection into the odd integers in `[1, N]`,
  proving `A.card ≤ (N + 1) / 2 ≤ N / 2 + 1`.

The remaining cases `r ≥ 2` are split at Bedert's theorem:
* `H1`: `r = 2` (no `a < min(b, c)` dividing `b + c`),
* `H2`: `r ≥ 3` (the open higher-summand regime).
-/

namespace OMA.R_Erdos13_erdos_13_variants_general_R4

open Finset

private lemma case_r_eq_zero :
    ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
      (∀ a ∈ A, ∀ (b : Fin 0 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) →
        ¬ (a ∣ ∑ i, b i)) →
      (A.card : ℝ) ≤ (N : ℝ) / ((0 : ℕ) + 1) + C := by
  refine ⟨0, fun N A _ hforb => ?_⟩
  have hAempty : A = ∅ := by
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    exact hforb a ha Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)
  subst hAempty
  simp only [Finset.card_empty, Nat.cast_zero, add_zero]
  positivity

private def oddPart (a : ℕ) : ℕ := a / 2 ^ a.factorization 2

private lemma oddPart_mul_pow (a : ℕ) : oddPart a * 2 ^ a.factorization 2 = a :=
  Nat.div_mul_cancel (Nat.ordProj_dvd a 2)

private lemma oddPart_odd {a : ℕ} (ha : a ≠ 0) : oddPart a % 2 = 1 := by
  have hndvd : ¬ 2 ∣ oddPart a := Nat.not_dvd_ordCompl Nat.prime_two ha
  omega

private lemma case_r_eq_one :
    ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
      (∀ a ∈ A, ∀ (b : Fin 1 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) →
        ¬ (a ∣ ∑ i, b i)) →
      (A.card : ℝ) ≤ (N : ℝ) / ((1 : ℕ) + 1) + C := by
  refine ⟨1, fun N A hsub hforb => ?_⟩
  have hprim : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ a ∣ b := by
    intro a ha b hb hab hdvd
    exact hforb a ha (fun _ => b) (fun _ => hb) (fun _ => hab) (by simpa using hdvd)
  let odds : Finset ℕ := (Icc 1 N).filter (fun m => m % 2 = 1)
  have hinj : Set.InjOn oddPart (A : Set ℕ) := by
    intro a ha b hb heq
    have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp (hsub ha)).1
    have hb_pos : 1 ≤ b := (Finset.mem_Icc.mp (hsub hb)).1
    have ha_eq := oddPart_mul_pow a
    have hb_eq := oddPart_mul_pow b
    rcases lt_trichotomy (a.factorization 2) (b.factorization 2) with hlt | heq_e | hgt
    · have hdvd : a ∣ b := by
        refine ⟨2 ^ (b.factorization 2 - a.factorization 2), ?_⟩
        symm
        calc a * 2 ^ (b.factorization 2 - a.factorization 2)
            = oddPart a * 2 ^ a.factorization 2 * 2 ^ (b.factorization 2 - a.factorization 2) := by rw [ha_eq]
          _ = oddPart b * (2 ^ a.factorization 2 * 2 ^ (b.factorization 2 - a.factorization 2)) := by rw [heq]; ring
          _ = oddPart b * 2 ^ (a.factorization 2 + (b.factorization 2 - a.factorization 2)) := by rw [← pow_add]
          _ = oddPart b * 2 ^ b.factorization 2 := by rw [Nat.add_sub_of_le hlt.le]
          _ = b := hb_eq
      have hlt_ab : a < b := by
        have h1 : 0 < oddPart a := by
          have := oddPart_odd (by omega : a ≠ 0)
          omega
        have hpow : 2 ^ a.factorization 2 < 2 ^ b.factorization 2 :=
          Nat.pow_lt_pow_right (by norm_num) hlt
        rw [← ha_eq, ← hb_eq, ← heq]
        exact Nat.mul_lt_mul_of_pos_left hpow h1
      exact False.elim (hprim a ha b hb hlt_ab hdvd)
    · rw [← ha_eq, ← hb_eq, heq, heq_e]
    · have hdvd : b ∣ a := by
        refine ⟨2 ^ (a.factorization 2 - b.factorization 2), ?_⟩
        symm
        calc b * 2 ^ (a.factorization 2 - b.factorization 2)
            = oddPart b * 2 ^ b.factorization 2 * 2 ^ (a.factorization 2 - b.factorization 2) := by rw [hb_eq]
          _ = oddPart a * (2 ^ b.factorization 2 * 2 ^ (a.factorization 2 - b.factorization 2)) := by rw [heq]; ring
          _ = oddPart a * 2 ^ (b.factorization 2 + (a.factorization 2 - b.factorization 2)) := by rw [← pow_add]
          _ = oddPart a * 2 ^ a.factorization 2 := by rw [Nat.add_sub_of_le hgt.le]
          _ = a := ha_eq
      have hlt_ba : b < a := by
        have h1 : 0 < oddPart b := by
          have := oddPart_odd (by omega : b ≠ 0)
          omega
        have hpow : 2 ^ b.factorization 2 < 2 ^ a.factorization 2 :=
          Nat.pow_lt_pow_right (by norm_num) hgt
        rw [← ha_eq, ← hb_eq, heq]
        exact Nat.mul_lt_mul_of_pos_left hpow h1
      exact False.elim (hprim b hb a ha hlt_ba hdvd)
  have hmaps : Set.MapsTo oddPart (A : Set ℕ) (odds : Set ℕ) := by
    intro a ha
    have haIcc := Finset.mem_Icc.mp (hsub ha)
    have hodd := oddPart_odd (by omega : a ≠ 0)
    have hle : oddPart a ≤ a := Nat.div_le_self a _
    simp only [odds, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hcard_le : A.card ≤ odds.card := Finset.card_le_card_of_injOn oddPart hmaps hinj
  have hodds_le : odds.card ≤ (N + 1) / 2 := by
    have hinj2 : Set.InjOn (fun m => (m - 1) / 2) (odds : Set ℕ) := by
      intro x hx y hy hxy
      simp only [odds, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    have hmaps2 : Set.MapsTo (fun m => (m - 1) / 2) (odds : Set ℕ) ((Finset.range ((N + 1) / 2)) : Set ℕ) := by
      intro x hx
      simp only [odds, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
      omega
    calc odds.card ≤ (Finset.range ((N + 1) / 2)).card := Finset.card_le_card_of_injOn _ hmaps2 hinj2
      _ = (N + 1) / 2 := Finset.card_range _
  have hnat : 2 * A.card ≤ N + 1 := by omega
  have hreal : 2 * (A.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hnat
  push_cast
  linarith

def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin 2 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / ((2 : ℕ) + 1) + C

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C

theorem main : H1 → H2 → type_of% @Erdos13.erdos_13.variants.general := by
  intro h1 h2 r
  rcases r with _ | _ | _ | r'
  · exact case_r_eq_zero
  · exact case_r_eq_one
  · exact h1
  · exact h2 (r' + 3) (by omega)

end OMA.R_Erdos13_erdos_13_variants_general_R4
