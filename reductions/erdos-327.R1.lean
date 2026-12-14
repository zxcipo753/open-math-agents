import OMAStatements.S_erdos_327

/-!
Reduces Erdős Problem 327 to pure-natural-number rational excess bounds `(m + 2) * N ≤ 2 * m * |A|`
split across even and odd cutoffs `N`, converting to real excess `c = 1 / max m₁ m₂`.
-/

namespace OMA.R_erdos_327_R1

open Filter OMA.S_erdos_327

/-- Pure-`ℕ` rational excess bound along even cutoffs `N = 2 * k`. -/
def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 * k) ∧ IsAdmissible 1 A ∧
      (m + 2) * (2 * k) ≤ 2 * m * A.card

/-- Pure-`ℕ` rational excess bound along odd cutoffs `N = 2 * k + 1`. -/
def H2 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 * k + 1) ∧ IsAdmissible 1 A ∧
      (m + 2) * (2 * k + 1) ≤ 2 * m * A.card

theorem main : H1 → H2 → type_of% @OMA.S_erdos_327.main := by
  intro h1 h2
  obtain ⟨m1, hm1, hE⟩ := h1
  obtain ⟨m2, hm2, hO⟩ := h2
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hE
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hO
  set m : ℕ := max m1 m2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm1 (le_max_left _ _))
  have hconv : ∀ (mi N : ℕ) (A : Finset ℕ), 0 < mi → mi ≤ m →
      (mi + 2) * N ≤ 2 * mi * A.card →
      (1 / 2 + (1 : ℝ) / (m : ℝ)) * (N : ℝ) ≤ (A.card : ℝ) := by
    intro mi N A hmi hle hineq
    have hmiR : (0 : ℝ) < (mi : ℝ) := by exact_mod_cast hmi
    have hleR : (mi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    have hinv : (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / (mi : ℝ) :=
      one_div_le_one_div_of_le hmiR hleR
    have hcast : ((mi : ℝ) + 2) * (N : ℝ) ≤ 2 * (mi : ℝ) * (A.card : ℝ) := by
      exact_mod_cast hineq
    have hstep : (1 / 2 + (1 : ℝ) / (mi : ℝ)) * (N : ℝ) ≤ (A.card : ℝ) := by
      have h2mi : (0 : ℝ) < 2 * (mi : ℝ) := by positivity
      have hdiv := (div_le_iff₀ h2mi).mpr (by linarith : ((mi : ℝ) + 2) * (N : ℝ) ≤ (A.card : ℝ) * (2 * (mi : ℝ)))
      have heq : ((mi : ℝ) + 2) * (N : ℝ) / (2 * (mi : ℝ)) =
          (1 / 2 + (1 : ℝ) / (mi : ℝ)) * (N : ℝ) := by
        field_simp [hmiR.ne']
      rwa [heq] at hdiv
    have hmono : (1 / 2 + (1 : ℝ) / (m : ℝ)) * (N : ℝ) ≤
        (1 / 2 + (1 : ℝ) / (mi : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    exact le_trans hmono hstep
  refine ⟨(1 : ℝ) / (m : ℝ), by positivity, Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun N hN => ?_⟩⟩
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · obtain ⟨A, hAsub, hAadm, hAcard⟩ := hN1 k (by omega)
    exact ⟨A, hAsub, hAadm, hconv m1 (2 * k) A hm1 (le_max_left _ _) hAcard⟩
  · obtain ⟨A, hAsub, hAadm, hAcard⟩ := hN2 k (by omega)
    exact ⟨A, hAsub, hAadm, hconv m2 (2 * k + 1) A hm2 (le_max_right _ _) hAcard⟩

end OMA.R_erdos_327_R1
