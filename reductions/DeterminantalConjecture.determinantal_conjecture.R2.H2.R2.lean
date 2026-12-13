import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R2

/-!
# Canonical `Fin k` Transport, Exact `k = 0, 1` and `t = 0` Discharges, and `k = 2` vs. `k ≥ 3` Split for `DeterminantalConjecture.determinantal_conjecture.R2.H2`

Unconditionally proves:
1. Canonical `Fin k` index transport via `e = Fintype.equivFin n`: `Matrix.reindex e e` preserves
   determinants, addition, multiplication, conjugate transpose (`star`), and diagonal matrices,
   reducing arbitrary finite types `n` to concrete `Fin k`.
2. Exact discharges for `t = (0, 0)`, `k = 0`, and `k = 1` (for `1 × 1` matrices, `K = z - star z`
   is purely imaginary so `B = star D` and `D * a * star D + B * b * star B = D * star D * (a + b)`
   gives exact equality).

Splits `DeterminantalConjecture.determinantal_conjecture.R2.H2` cleanly into:
- `H1`: the `2 × 2` case (`Fin 2`, `t ≠ (0, 0)`);
- `H2`: higher dimensions `k ≥ 3` (`Fin k`, `t ≠ (0, 0)`).
-/

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R2

open Matrix
open scoped BigOperators

private lemma fin_zero_discharge (x : Matrix (Fin 0) (Fin 0) (ℚ × ℚ))
    (a b : Fin 0 → ℚ × ℚ) (t : ℚ × ℚ) :
    let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
    let X : Matrix (Fin 0) (Fin 0) ℂ := fun i j => c (x i j)
    let K := X - star X
    let D := 1 + K
    let B := 1 - K
    ∃ σ : Equiv.Perm (Fin 0),
      (c t * (D * diagonal (fun i => c (a i)) * star D +
        B * diagonal (fun i => c (b i)) * star B).det).re ≤
      (c t * (D.det * (star D).det) * ∏ i, (c (a i) + c (b (σ i)))).re := by
  intro c X K D B
  refine ⟨1, ?_⟩
  simp [Matrix.det_isEmpty]

private lemma fin_one_discharge (x : Matrix (Fin 1) (Fin 1) (ℚ × ℚ))
    (a b : Fin 1 → ℚ × ℚ) (t : ℚ × ℚ) :
    let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
    let X : Matrix (Fin 1) (Fin 1) ℂ := fun i j => c (x i j)
    let K := X - star X
    let D := 1 + K
    let B := 1 - K
    ∃ σ : Equiv.Perm (Fin 1),
      (c t * (D * diagonal (fun i => c (a i)) * star D +
        B * diagonal (fun i => c (b i)) * star B).det).re ≤
      (c t * (D.det * (star D).det) * ∏ i, (c (a i) + c (b (σ i)))).re := by
  intro c X K D B
  refine ⟨1, ?_⟩
  apply le_of_eq
  congr 1
  have hKstar : star (K 0 0) = -K 0 0 := by
    simp only [K, Matrix.sub_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_sub, star_star]
    ring
  rw [Matrix.det_fin_one, Matrix.det_fin_one, Matrix.det_fin_one, Fin.prod_univ_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_one,
    ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.sub_apply, Matrix.one_apply, Equiv.Perm.one_apply, D, B]
  simp only [star_add, star_sub, star_one, hKstar]
  ring

private lemma transport_equiv {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m)
    (x : Matrix n n (ℚ × ℚ)) (a b : n → ℚ × ℚ) (t : ℚ × ℚ)
    (h : let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
      let X' : Matrix m m ℂ := fun i j => c (x (e.symm i) (e.symm j))
      let K' := X' - star X'
      let D' := 1 + K'
      let B' := 1 - K'
      ∃ τ : Equiv.Perm m,
        (c t * (D' * diagonal (fun i => c (a (e.symm i))) * star D' +
          B' * diagonal (fun i => c (b (e.symm i))) * star B').det).re ≤
        (c t * (D'.det * (star D').det) * ∏ i, (c (a (e.symm i)) + c (b (e.symm (τ i))))).re) :
    let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
    let X : Matrix n n ℂ := fun i j => c (x i j)
    let K := X - star X
    let D := 1 + K
    let B := 1 - K
    ∃ σ : Equiv.Perm n,
      (c t * (D * diagonal (fun i => c (a i)) * star D +
        B * diagonal (fun i => c (b i)) * star B).det).re ≤
      (c t * (D.det * (star D).det) * ∏ i, (c (a i) + c (b (σ i)))).re := by
  intro c X K D B
  obtain ⟨τ, hτ⟩ := h
  let σ : Equiv.Perm n := e.trans (τ.trans e.symm)
  refine ⟨σ, ?_⟩
  let X' : Matrix m m ℂ := fun i j => c (x (e.symm i) (e.symm j))
  let K' := X' - star X'
  let D' := 1 + K'
  let B' := 1 - K'
  let R : Matrix n n ℂ ≃ₐ[ℂ] Matrix m m ℂ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hX : R X = X' := by
    ext i j; rfl
  have hstar : ∀ M : Matrix n n ℂ, R (star M) = star (R M) := by
    intro M; ext i j; simp [R, Matrix.star_eq_conjTranspose, Matrix.reindex_apply]
  have hK : R K = K' := by
    dsimp only [K, K']
    rw [map_sub, hstar, hX]
  have hD : R D = D' := by
    dsimp only [D, D']
    rw [map_add, map_one, hK]
  have hB : R B = B' := by
    dsimp only [B, B']
    rw [map_sub, map_one, hK]
  have hdiag : ∀ f : n → ℂ, R (diagonal f) = diagonal (fun i => f (e.symm i)) := by
    intro f
    ext i j
    simp only [R, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp [hij, hne]
  have hdet_R : ∀ M : Matrix n n ℂ, (R M).det = M.det := fun M => Matrix.det_reindex_self e M
  have hdet_sum : (D * diagonal (fun i => c (a i)) * star D +
      B * diagonal (fun i => c (b i)) * star B).det =
      (D' * diagonal (fun i => c (a (e.symm i))) * star D' +
      B' * diagonal (fun i => c (b (e.symm i))) * star B').det := by
    rw [← hdet_R]
    congr 1
    rw [map_add, map_mul, map_mul, map_mul, map_mul,
      hD, hB, hstar, hstar, hD, hB, hdiag, hdiag]
  have hdet_D : D.det = D'.det := by
    rw [← hdet_R, hD]
  have hdet_sD : (star D).det = (star D').det := by
    rw [← hdet_R, hstar, hD]
  have hprod : (∏ i : n, (c (a i) + c (b (σ i)))) =
      (∏ j : m, (c (a (e.symm j)) + c (b (e.symm (τ j))))) := by
    refine Fintype.prod_equiv e _ _ fun i => ?_
    simp [σ]
  rw [hdet_sum, hdet_D, hdet_sD, hprod]
  exact hτ

/-- The `2 × 2` Gaussian-rational Marcus–de Oliveira determinantal inequality with nonzero direction. -/
def H1 : Prop :=
  ∀ (x : Matrix (Fin 2) (Fin 2) (ℚ × ℚ)) (a b : Fin 2 → ℚ × ℚ) (t : ℚ × ℚ),
    t ≠ (0, 0) →
    let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
    let X : Matrix (Fin 2) (Fin 2) ℂ := fun i j => c (x i j)
    let K := X - star X
    let D := 1 + K
    let B := 1 - K
    ∃ σ : Equiv.Perm (Fin 2),
      (c t * (D * diagonal (fun i => c (a i)) * star D +
        B * diagonal (fun i => c (b i)) * star B).det).re ≤
      (c t * (D.det * (star D).det) * ∏ i, (c (a i) + c (b (σ i)))).re

/-- Higher-order (`k ≥ 3`) Gaussian-rational Marcus–de Oliveira determinantal inequality with
nonzero direction. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (x : Matrix (Fin k) (Fin k) (ℚ × ℚ)) (a b : Fin k → ℚ × ℚ) (t : ℚ × ℚ),
      t ≠ (0, 0) →
      let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
      let X : Matrix (Fin k) (Fin k) ℂ := fun i j => c (x i j)
      let K := X - star X
      let D := 1 + K
      let B := 1 - K
      ∃ σ : Equiv.Perm (Fin k),
        (c t * (D * diagonal (fun i => c (a i)) * star D +
          B * diagonal (fun i => c (b i)) * star B).det).re ≤
        (c t * (D.det * (star D).det) * ∏ i, (c (a i) + c (b (σ i)))).re

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R2.H2 := by
  intro h1 h2 n _ _ x a b t
  by_cases ht : t = (0, 0)
  · subst ht
    refine ⟨1, ?_⟩
    simp
  · generalize hk : Fintype.card n = k
    let e : n ≃ Fin k := Fintype.equivFinOfCardEq hk
    refine transport_equiv e x a b t ?_
    let x' : Matrix (Fin k) (Fin k) (ℚ × ℚ) := fun i j => x (e.symm i) (e.symm j)
    let a' : Fin k → ℚ × ℚ := fun i => a (e.symm i)
    let b' : Fin k → ℚ × ℚ := fun i => b (e.symm i)
    rcases k with _ | _ | _ | m
    · exact fin_zero_discharge x' a' b' t
    · exact fin_one_discharge x' a' b' t
    · exact h1 x' a' b' t ht
    · exact h2 (m + 3) (by omega) x' a' b' t ht

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R2
