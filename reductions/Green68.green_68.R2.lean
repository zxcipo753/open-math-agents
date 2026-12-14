import FormalConjectures.GreensOpenProblems.«68»

/-!
# Unconditional Small-Arc Algebraic Discharge and Density Split for Green's Problem 68 (`R2`)

Unconditionally proves two regimes of `Green68.green_68`:
1. Every set `A ⊆ 𝔽_p^2` with `A.card ≤ 3` lies completely on the zero locus of the nonzero
   polynomial `F = ∏_{a ∈ A} (X_0 - a_0)` of total degree `≤ A.card ≤ 3`, giving `numOffCurve F A = 0`.
2. Every set `A ⊆ 𝔽_p^2` with `(A.card : ℝ) ≤ ε * p` satisfies `numOffCurve F A ≤ A.card ≤ ε * p`
   for `F = X_0 - C 0` (nonzero of degree `1 ≤ 3`).

Splits the remaining nontrivial odd-prime arcs (`3 ≤ p`, `3 < A.card`, `ε * p < A.card`) into:
- `H1`: medium-density arcs (`2 * A.card ≤ p`),
- `H2`: high-density arcs (`p < 2 * A.card`).
-/

namespace OMA.R_Green68_green_68_R2

open Green68

private lemma X0_sub_C_ne_zero {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)) ≠ 0 := by
  intro h
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) h
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C, if_pos rfl,
    if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero,
    MvPolynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

private lemma totalDegree_X0_sub_C_le {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
  calc
    (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)).totalDegree
        ≤ max (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)).totalDegree
            (MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
    _ ≤ max 1 0 := max_le_max (by rw [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_C])
    _ = 1 := by norm_num

private lemma exists_cubic_vanishing_of_card_le_three {p : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (hA : A.card ≤ 3) :
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ numOffCurve F A = 0 := by
  refine ⟨∏ a ∈ A, (MvPolynomial.X 0 - MvPolynomial.C (a 0)), ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro a _
    exact X0_sub_C_ne_zero (a 0)
  · calc
      (∏ a ∈ A, (MvPolynomial.X 0 - MvPolynomial.C (a 0) : MvPolynomial (Fin 2) (ZMod p))).totalDegree
          ≤ ∑ a ∈ A, (MvPolynomial.X 0 - MvPolynomial.C (a 0) : MvPolynomial (Fin 2) (ZMod p)).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _a ∈ A, 1 := Finset.sum_le_sum (fun a _ => totalDegree_X0_sub_C_le (a 0))
      _ = A.card := by simp
      _ ≤ 3 := hA
  · unfold numOffCurve
    have hemp : A.filter (fun x =>
        MvPolynomial.eval x (∏ a ∈ A, (MvPolynomial.X 0 - MvPolynomial.C (a 0))) ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hne
      apply hne
      rw [map_prod]
      exact Finset.prod_eq_zero hx (by simp)
    rw [hemp, Finset.card_empty]

/-- Medium-density nontrivial arcs (`3 ≤ p`, `3 < A.card`, `ε * p < A.card`, `2 * A.card ≤ p`). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → 3 ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      3 < A.card → ε * (p : ℝ) < (A.card : ℝ) → 2 * A.card ≤ p →
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
        (numOffCurve F A : ℝ) ≤ ε * p

/-- High-density nontrivial arcs (`3 ≤ p`, `3 < A.card`, `ε * p < A.card`, `p < 2 * A.card`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → 3 ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      3 < A.card → ε * (p : ℝ) < (A.card : ℝ) → p < 2 * A.card →
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
        (numOffCurve F A : ℝ) ≤ ε * p

theorem main : H1 → H2 → type_of% @Green68.green_68 := by
  intro h1 h2 ε hε
  rcases h1 ε hε with ⟨p1, hp1⟩
  rcases h2 ε hε with ⟨p2, hp2⟩
  refine ⟨max (max p1 p2) 3, fun p _ hp A hA => ?_⟩
  have hp1' : p1 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp2' : p2 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  by_cases hsmall : A.card ≤ 3
  · rcases exists_cubic_vanishing_of_card_le_three A hsmall with ⟨F, hFne, hFdeg, hFoff⟩
    refine ⟨F, hFne, hFdeg, ?_⟩
    rw [hFoff, Nat.cast_zero]
    positivity
  · by_cases hsparse : (A.card : ℝ) ≤ ε * (p : ℝ)
    · refine ⟨MvPolynomial.X 0 - MvPolynomial.C 0, X0_sub_C_ne_zero 0,
        le_trans (totalDegree_X0_sub_C_le 0) (by norm_num), ?_⟩
      have hoff : (numOffCurve (MvPolynomial.X 0 - MvPolynomial.C 0) A : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le A _
      exact le_trans hoff hsparse
    · have hgt3 : 3 < A.card := lt_of_not_ge hsmall
      have hgtε : ε * (p : ℝ) < (A.card : ℝ) := lt_of_not_ge hsparse
      by_cases hmid : 2 * A.card ≤ p
      · exact hp1 p hp1' hp3 A hA hgt3 hgtε hmid
      · exact hp2 p hp2' hp3 A hA hgt3 hgtε (lt_of_not_ge hmid)

end OMA.R_Green68_green_68_R2
