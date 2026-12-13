import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

/-!
# Projective Scale Normalization (`δ = 1 ∨ δ = 0`) and `2 ≤ d ≤ 4` vs. `d ≥ 5` Frontier Split for McMullen's Problem (`R2.H2`)

Unconditionally proves scale invariance of projective transformations: if `(A, b, c, δ)` maps `x`
into convex position with `δ ≠ 0`, then rescaling `(A, b, c, δ)` by `δ⁻¹` yields an invertible
projective transformation with `δ' = 1` producing the exact same image points. Hence `ProjToConvex x`
is equivalent to existence of a valid projective map with `δ = 1 ∨ (δ = 0 ∧ c ≠ 0)`.

Splits `wp-mcmullen-problem-on-projectively-transforming-sets-of-points-into-convex-positio.R2.H2`
cleanly along the classical known/open boundary into:
- `H1`: known low dimensions `d ∈ {2, 3, 4}` (Larman; Forge–Las Vergnas–Schuchert), with
  normalized projective obstructions (`δ = 1 ∨ (δ = 0 ∧ c ≠ 0)`);
- `H2`: the open higher-dimensional frontier `d ≥ 5`, with normalized projective obstructions.
-/

namespace OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R2

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

private lemma projToConvex_normalized {d n : ℕ} (hn : 0 < n) {x : Fin n → (Fin d → ℝ)}
    (h : ProjToConvex x) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (δ : ℝ),
      (δ = 1 ∨ (δ = 0 ∧ c ≠ 0)) ∧
      (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i) (Matrix.of fun (_ : Unit) j => c j)
          (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det ≠ 0 ∧
      (∀ i, c ⬝ᵥ x i + δ ≠ 0) ∧
      ConvexPos (fun i => (c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b)) := by
  obtain ⟨A, b, c, δ, hdet, hne, hconv⟩ := h
  by_cases hδ : δ = 0
  · subst hδ
    have hc : c ≠ 0 := by
      intro hc0
      subst hc0
      have h0 := hne ⟨0, hn⟩
      simp at h0
    exact ⟨A, b, c, 0, Or.inr ⟨rfl, hc⟩, hdet, hne, hconv⟩
  · let lam : ℝ := δ⁻¹
    have hlam : lam ≠ 0 := inv_ne_zero hδ
    refine ⟨lam • A, lam • b, lam • c, 1, Or.inl rfl, ?_, ?_, ?_⟩
    · have hmat :
          Matrix.fromBlocks (lam • A) (Matrix.of fun i (_ : Unit) => (lam • b) i)
            (Matrix.of fun (_ : Unit) j => (lam • c) j)
            (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℝ)) =
          lam • Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
            (Matrix.of fun (_ : Unit) j => c j)
            (Matrix.of fun (_ : Unit) (_ : Unit) => δ) := by
        ext i j
        rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;> simp [lam, inv_mul_cancel₀ hδ]
      rw [hmat, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hlam) hdet
    · intro i
      have hval : (lam • c) ⬝ᵥ x i + 1 = lam * (c ⬝ᵥ x i + δ) := by
        rw [smul_dotProduct, smul_eq_mul, mul_add]
        simp [lam, inv_mul_cancel₀ hδ]
      rw [hval]
      exact mul_ne_zero hlam (hne i)
    · have hfun : (fun i => ((lam • c) ⬝ᵥ x i + 1)⁻¹ • ((lam • A).mulVec (x i) + lam • b)) =
          (fun i => (c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b)) := by
        funext i
        have hden : (lam • c) ⬝ᵥ x i + 1 = lam * (c ⬝ᵥ x i + δ) := by
          rw [smul_dotProduct, smul_eq_mul, mul_add]
          simp [lam, inv_mul_cancel₀ hδ]
        have hnum : (lam • A).mulVec (x i) + lam • b = lam • (A.mulVec (x i) + b) := by
          rw [Matrix.smul_mulVec, smul_add]
        rw [hden, hnum, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one]
      rwa [hfun]

/-- Known low dimensions `2 ≤ d ≤ 4` with normalized projective obstructions. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 4 →
    ∃ x : Fin (2 * d + 2) → (Fin d → ℝ), GenPos x ∧
      ∀ (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (δ : ℝ),
        (δ = 1 ∨ (δ = 0 ∧ c ≠ 0)) →
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i) (Matrix.of fun (_ : Unit) j => c j)
            (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det ≠ 0 →
        (∀ i, c ⬝ᵥ x i + δ ≠ 0) →
        ¬ ConvexPos (fun i => (c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b))

/-- Open higher-dimensional frontier `5 ≤ d` with normalized projective obstructions. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    ∃ x : Fin (2 * d + 2) → (Fin d → ℝ), GenPos x ∧
      ∀ (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (δ : ℝ),
        (δ = 1 ∨ (δ = 0 ∧ c ≠ 0)) →
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i) (Matrix.of fun (_ : Unit) j => c j)
            (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det ≠ 0 →
        (∀ i, c ⬝ᵥ x i + δ ≠ 0) →
        ¬ ConvexPos (fun i => (c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b))

theorem main : H1 → H2 →
    OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H2 := by
  intro hlow hhigh d hd hMc
  have hobs : ∃ x : Fin (2 * d + 2) → (Fin d → ℝ), GenPos x ∧
      ∀ (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (δ : ℝ),
        (δ = 1 ∨ (δ = 0 ∧ c ≠ 0)) →
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i) (Matrix.of fun (_ : Unit) j => c j)
            (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det ≠ 0 →
        (∀ i, c ⬝ᵥ x i + δ ≠ 0) →
        ¬ ConvexPos (fun i => (c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b)) := by
    by_cases hd4 : d ≤ 4
    · exact hlow d hd hd4
    · exact hhigh d (by omega)
  obtain ⟨x, hx, hno⟩ := hobs
  obtain ⟨A, b, c, δ, hnorm, hdet, hne, hconv⟩ :=
    projToConvex_normalized (by omega : 0 < 2 * d + 2) (hMc x hx)
  exact hno A b c δ hnorm hdet hne hconv

end OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R2
