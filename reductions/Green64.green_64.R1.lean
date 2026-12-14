import FormalConjectures.GreensOpenProblems.«64»

/-!
# Shifted von Mangoldt–Liouville Cancellation Reduction for Green's Problem 64

Reduces `{p : ℕ | p.Prime ∧ Odd (Ω (p - 2))}.Infinite` into two analytic number theory
statements about the von Mangoldt function:
- `H1`: nontrivial cancellation in the shifted von Mangoldt–Liouville sum
  `∑_{3 ≤ n ≤ N} Λ(n) (-1)^{Ω(n - 2)} ≤ θ ∑_{3 ≤ n ≤ N} Λ(n)` for some `θ < 1` infinitely often,
- `H2`: negligibility of proper prime powers in Chebyshev's `ψ(N)`
  (`∑_{3 ≤ n ≤ N, ¬ n.Prime} Λ(n) ≤ ε ∑_{3 ≤ n ≤ N} Λ(n)` eventually for every `ε > 0`).
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace OMA.R_Green64_green_64_R1

private lemma exists_k_primes_ge_three (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, 3 ≤ p ∧ p.Prime := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    let M : ℕ := max 3 (S.sup id + 1)
    obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes M
    have hp3 : 3 ≤ p := le_trans (le_max_left _ _) hpM
    have hp_not : p ∉ S := by
      intro hmem
      have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
      have hlt : S.sup id < p := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hpM)
      omega
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hp_not, hcard], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ⟨hp3, hp⟩
    · exact hS q hqS

private lemma psi_unbounded (B : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B ≤ ∑ n ∈ Finset.Icc 3 N, vonMangoldt n := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (B / Real.log 2)
  obtain ⟨S, hcard, hS⟩ := exists_k_primes_ge_three k
  let N₀ : ℕ := max 3 (S.sup id)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsub : S ⊆ Finset.Icc 3 N := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨(hS p hp).1, le_trans (le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)) hN⟩
  have hle1 : ∑ p ∈ S, vonMangoldt p ≤ ∑ n ∈ Finset.Icc 3 N, vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
  have hle2 : (k : ℝ) * Real.log 2 ≤ ∑ p ∈ S, vonMangoldt p := by
    calc (k : ℝ) * Real.log 2
        = ∑ _p ∈ S, Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ p ∈ S, vonMangoldt p := by
          apply Finset.sum_le_sum
          intro p hp
          rw [vonMangoldt_apply_prime (hS p hp).2]
          apply Real.log_le_log (by norm_num)
          have := (hS p hp).1
          exact_mod_cast (show 2 ≤ p by omega)
  have hB : B < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk
  linarith

/-- Shifted von Mangoldt–Liouville cancellation below a strict fraction `θ < 1` infinitely often. -/
def H1 : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    (∑ n ∈ Finset.Icc 3 N, vonMangoldt n * ((-1 : ℝ) ^ (Ω (n - 2)))) ≤
      θ * (∑ n ∈ Finset.Icc 3 N, vonMangoldt n)

/-- Proper prime powers contribute an arbitrarily small fraction of Chebyshev's `ψ(N)`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (∑ n ∈ (Finset.Icc 3 N).filter (fun n => ¬ n.Prime), vonMangoldt n) ≤
      ε * (∑ n ∈ Finset.Icc 3 N, vonMangoldt n)

theorem main : H1 → H2 → type_of% @Green64.green_64 := by
  rintro ⟨θ, hθ, h1⟩ h2
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  let M' : ℕ := max 3 (M + 1)
  have hε_pos : (0 : ℝ) < (1 - θ) / 5 := by linarith
  obtain ⟨N₁, hN₁⟩ := h2 ((1 - θ) / 5) hε_pos
  let C : ℝ := ∑ n ∈ Finset.Icc 3 M', vonMangoldt n
  obtain ⟨N₂, hN₂⟩ := psi_unbounded (max 1 (C / ((1 - θ) / 5)))
  obtain ⟨N, hN_ge, hN_le⟩ := h1 (max M' (max N₁ N₂))
  have hNM' : M' ≤ N := le_trans (le_max_left _ _) hN_ge
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
  let I := Finset.Icc 3 N
  let good := I.filter (fun n => n.Prime ∧ M' ≤ n)
  let bad := I.filter (fun n => ¬ (n.Prime ∧ M' ≤ n))
  have hsplit_main :
      ∑ n ∈ I, vonMangoldt n * ((-1 : ℝ) ^ (Ω (n - 2))) =
        (∑ n ∈ good, vonMangoldt n * ((-1 : ℝ) ^ (Ω (n - 2)))) +
        (∑ n ∈ bad, vonMangoldt n * ((-1 : ℝ) ^ (Ω (n - 2)))) :=
    (Finset.sum_filter_add_sum_filter_not I (fun n => n.Prime ∧ M' ≤ n) _).symm
  have hsplit_psi : ∑ n ∈ I, vonMangoldt n = (∑ n ∈ good, vonMangoldt n) + ∑ n ∈ bad, vonMangoldt n :=
    (Finset.sum_filter_add_sum_filter_not I (fun n => n.Prime ∧ M' ≤ n) _).symm
  have hgood_eq : ∑ n ∈ good, vonMangoldt n * ((-1 : ℝ) ^ (Ω (n - 2))) = ∑ n ∈ good, vonMangoldt n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnp : n.Prime := (Finset.mem_filter.mp hn).2.1
    have hnM : M' ≤ n := (Finset.mem_filter.mp hn).2.2
    have hnot_odd : ¬ Odd (Ω (n - 2)) := by
      intro hodd
      have hleM : n ≤ M := hM ⟨hnp, hodd⟩
      have : M + 1 ≤ M' := le_max_right _ _
      omega
    have heven : Even (Ω (n - 2)) := Nat.not_odd_iff_even.mp hnot_odd
    rw [heven.neg_one_pow, mul_one]
  have hbad_ge : -(∑ n ∈ bad, vonMangoldt n) ≤ ∑ n ∈ bad, vonMangoldt n * ((-1 : ℝ) ^ (Ω (n - 2))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro n _
    have hnn : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    rcases Nat.even_or_odd (Ω (n - 2)) with he | ho
    · rw [he.neg_one_pow, mul_one]; linarith
    · rw [ho.neg_one_pow]; linarith
  have hbad_sub : bad ⊆ I.filter (fun n => ¬ n.Prime) ∪ Finset.Icc 3 M' := by
    intro n hn
    have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
    have hnb : ¬ (n.Prime ∧ M' ≤ n) := (Finset.mem_filter.mp hn).2
    by_cases hp : n.Prime
    · apply Finset.mem_union_right
      rw [Finset.mem_Icc] at hnI ⊢
      have hlt : ¬ M' ≤ n := fun h => hnb ⟨hp, h⟩
      exact ⟨hnI.1, by omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, hp⟩)
  have hbad_le : ∑ n ∈ bad, vonMangoldt n ≤ (∑ n ∈ I.filter (fun n => ¬ n.Prime), vonMangoldt n) + C := by
    have hunion : ∑ n ∈ I.filter (fun n => ¬ n.Prime) ∪ Finset.Icc 3 M', vonMangoldt n +
        ∑ n ∈ I.filter (fun n => ¬ n.Prime) ∩ Finset.Icc 3 M', vonMangoldt n =
        (∑ n ∈ I.filter (fun n => ¬ n.Prime), vonMangoldt n) + ∑ n ∈ Finset.Icc 3 M', vonMangoldt n :=
      Finset.sum_union_inter
    have hinter_nn : 0 ≤ ∑ n ∈ I.filter (fun n => ¬ n.Prime) ∩ Finset.Icc 3 M', vonMangoldt n :=
      Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hsub_le : ∑ n ∈ bad, vonMangoldt n ≤
        ∑ n ∈ I.filter (fun n => ¬ n.Prime) ∪ Finset.Icc 3 M', vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun _ _ _ => vonMangoldt_nonneg)
    dsimp only [C]
    linarith
  have hnonprime : ∑ n ∈ I.filter (fun n => ¬ n.Prime), vonMangoldt n ≤ ((1 - θ) / 5) * ∑ n ∈ I, vonMangoldt n :=
    hN₁ N hNN₁
  have hpsi_big : max 1 (C / ((1 - θ) / 5)) ≤ ∑ n ∈ I, vonMangoldt n := hN₂ N hNN₂
  have hpsi_pos : (0 : ℝ) < ∑ n ∈ I, vonMangoldt n :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hpsi_big)
  have hC_le : C ≤ ((1 - θ) / 5) * ∑ n ∈ I, vonMangoldt n := by
    have h1' : C / ((1 - θ) / 5) ≤ ∑ n ∈ I, vonMangoldt n := le_trans (le_max_right _ _) hpsi_big
    have := (div_le_iff₀ hε_pos).mp h1'
    linarith
  have hbad_bound : ∑ n ∈ bad, vonMangoldt n ≤ 2 * ((1 - θ) / 5) * ∑ n ∈ I, vonMangoldt n := by linarith
  have hlower : (1 - 4 * ((1 - θ) / 5)) * ∑ n ∈ I, vonMangoldt n ≤
      ∑ n ∈ I, vonMangoldt n * ((-1 : ℝ) ^ (Ω (n - 2))) := by
    linarith
  have hstrict : θ * ∑ n ∈ I, vonMangoldt n < (1 - 4 * ((1 - θ) / 5)) * ∑ n ∈ I, vonMangoldt n := by
    nlinarith
  linarith

end OMA.R_Green64_green_64_R1
