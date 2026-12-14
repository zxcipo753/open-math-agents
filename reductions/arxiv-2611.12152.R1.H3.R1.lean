import OMAReductions.R_arxiv_2611_12152_R1

namespace OMA.R_arxiv_2611_12152_R1_H3_R1

open Set MeasureTheory OMA.R_arxiv_2611_12152_R1

/-- Integrability and a finite family of signed square tests below the conductor. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Odd →
    ∀ θ : ℝ → ℝ, (∀ t, θ t = ∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) →
    ¬ (∀ t : ℝ, 1 ≤ t → 0 < θ t) →
    let x := fun t : ℝ => (Real.log t / 2) ^ 2
    let W := fun t : ℝ => θ t * t ^ (-(1 / 4 : ℝ))
    (∀ m : ℕ, IntegrableOn (fun t => W t * x t ^ m) (Ioi 1)) ∧
    ∀ m : ℕ, m < N →
      0 ≤ ∫ t in Ioi (1 : ℝ), W t * x t ^ m * (x t - 1)^2

/-- One balance test at the conductor. Discard any positive contribution
below the cutoff before comparing the negative mass with the far tail. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Odd →
    ∀ θ : ℝ → ℝ, (∀ t, θ t = ∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))) →
    ¬ (∀ t : ℝ, 1 ≤ t → 0 < θ t) →
    let x := fun t : ℝ => (Real.log t / 2) ^ 2
    let W := fun t : ℝ => θ t * t ^ (-(1 / 4 : ℝ))
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 1) ∧ 0 ≤ (∫ t in Ioi (1 : ℝ), B t) ∧
      ∀ t : ℝ, 1 < t → B t ≤ W t * x t ^ N * (x t - 1)^2 ∧
        (t < N → B t ≤ 0)

theorem main : H1 → H2 → OMA.R_arxiv_2611_12152_R1.H3 := by
  intro low balance N hN χ hp hn hq ho hsign
  let θ := fun t : ℝ => ∑' k : ℕ, ((k + 1 : ℝ) * (χ (k + 1 : ℕ)).re) *
      Real.exp (-Real.pi * t * ((k + 1 : ℝ) ^ 2) / (N : ℝ))
  let x := fun t : ℝ => (Real.log t / 2) ^ 2
  let W := fun t : ℝ => θ t * t ^ (-(1 / 4 : ℝ))
  let f := fun (m : ℕ) (t : ℝ) => W t * x t ^ m
  let M := fun m : ℕ => ∫ t in Ioi (1 : ℝ), f m t
  obtain ⟨hint, small⟩ := low N χ hp hn hq ho θ (fun _ => rfl) hsign
  obtain ⟨B, hiB, hB, hb⟩ := balance N χ hp hn hq ho θ (fun _ => rfl) hsign
  have mono : MonotoneOn x (Ici 1) := by
    intro a ha b _ hab
    have ha' : 1 ≤ a := ha
    exact pow_le_pow_left₀ (div_nonneg (Real.log_nonneg ha') zero_le_two)
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hab) zero_le_two) 2
  have nonneg (t : ℝ) (ht : (N : ℝ) ≤ t) : 0 ≤ W t := by
    have h : 0 ≤ θ t := le_trans (by positivity) (theta_odd_ge_half_exp_of_ge χ ht)
    exact mul_nonneg h (Real.rpow_nonneg ((Nat.cast_nonneg N).trans ht) _)
  have hi (m : ℕ) : IntegrableOn (f m) (Ioi 1) := hint m
  have convex (m : ℕ) : M (m+1) - M m ≤ M (m+2) - M (m+1) := by
    let D := fun t => f m t * (x t - 1)^2
    have eq : D = fun t => (f (m+2) t - f (m+1) t) - (f (m+1) t - f m t) := by
      funext t
      simp only [D, f, pow_succ]
      ring
    have hiD : IntegrableOn D (Ioi 1) := by
      rw [eq]
      exact ((hi _).sub (hi _)).sub ((hi _).sub (hi _))
    have pos : 0 ≤ ∫ t in Ioi (1 : ℝ), D t := by
      by_cases hm : m < N
      · exact small m hm
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hm)
      have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
      have cmp (t : ℝ) (ht : 1 < t) : x N ^ k * B t ≤ D t := by
        have hxt : 0 ≤ x t := sq_nonneg _
        have hxN : 0 ≤ x N := sq_nonneg _
        have aux : D t = x t ^ k * (W t * x t ^ N * (x t - 1)^2) := by
          simp only [D, f, hk, pow_add]
          ring
        rw [aux]
        rcases lt_or_ge t (N : ℝ) with h | h
        · have hpow := pow_le_pow_left₀ hxt (mono ht.le hN1 h.le) k
          exact (mul_le_mul_of_nonpos_right hpow ((hb t ht).2 h)).trans
            (mul_le_mul_of_nonneg_left (hb t ht).1 (pow_nonneg hxt k))
        · have hpow := pow_le_pow_left₀ hxN (mono hN1 ht.le h) k
          exact (mul_le_mul_of_nonneg_left (hb t ht).1 (pow_nonneg hxN k)).trans
            (mul_le_mul_of_nonneg_right hpow
              (mul_nonneg (mul_nonneg (nonneg t h) (pow_nonneg hxt _)) (sq_nonneg _)))
      have le := integral_mono_ae (hiB.const_mul (x N ^ k)) hiD
        ((ae_restrict_mem measurableSet_Ioi).mono cmp)
      rw [integral_const_mul] at le
      exact (mul_nonneg (pow_nonneg (sq_nonneg _) _) hB).trans le
    have diff (i j : ℕ) : IntegrableOn (fun t => f i t - f j t) (Ioi 1) :=
      (hi i).sub (hi j)
    rw [eq, integral_sub (diff (m+2) (m+1)) (diff (m+1) m),
      integral_sub (hi _) (hi _), integral_sub (hi _) (hi _)] at pos
    exact sub_nonneg.mp pos
  have connect (m : ℕ) : M m = ∫ t in Ioi (1 : ℝ),
      θ t * (Real.log t / 2) ^ (2*m) * t ^ (-(1/4 : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [f, W, x, pow_mul]
    ring
  intro i j hij hinc
  change (∫ t in Ioi (1 : ℝ), θ t * (Real.log t / 2) ^ (2*i) * t ^ (-(1/4 : ℝ))) <
    (∫ t in Ioi (1 : ℝ), θ t * (Real.log t / 2) ^ (2*(i+1)) * t ^ (-(1/4 : ℝ))) at hinc
  rw [← connect, ← connect] at hinc
  have hmono : Monotone (fun m => M (m+1) - M m) := monotone_nat_of_le_succ convex
  have ans : M j ≤ M (j+1) := sub_nonneg.mp ((sub_pos.mpr hinc).le.trans (hmono hij.le))
  rw [connect, connect] at ans
  exact ans

end OMA.R_arxiv_2611_12152_R1_H3_R1
