import OMAStatements.S_arxiv_2212_09890
import Mathlib

/-!
# Reduction `arxiv-2212.09890.R2`

Eliminates the linear-form case `d = 1` unconditionally: four linear forms cutting out a
finite-dimensional quotient of `k[x₀, …, x₃]` cannot share a nonzero common root (otherwise
evaluation along that line yields a surjective algebra homomorphism onto `k[t]`), so they span all
degree-`1` forms and every positive-degree piece vanishes, making `HasWLP` immediate with `ℓ = 0`.
The remaining cases `2 ≤ d` split into low degrees `2 ≤ d ≤ 5` (`H1`) and higher degrees `6 ≤ d`
(`H2`).
-/

namespace OMA.R_arxiv_2212_09890_R2

open MvPolynomial OMA.S_arxiv_2212_09890

/-- Weak Lefschetz Property for height-`4` artinian equigenerated complete intersections of degree
`2 ≤ d ≤ 5`. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → d ≤ 5 →
    ∀ F : Fin 4 → MvPolynomial (Fin 4) k,
      (∀ i, F i ∈ homogeneousSubmodule (Fin 4) k d) →
      FiniteDimensional k (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range F)) →
      HasWLP (Ideal.span (Set.range F))

/-- Weak Lefschetz Property for height-`4` artinian equigenerated complete intersections of degree
`6 ≤ d`. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 6 ≤ d →
    ∀ F : Fin 4 → MvPolynomial (Fin 4) k,
      (∀ i, F i ∈ homogeneousSubmodule (Fin 4) k d) →
      FiniteDimensional k (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range F)) →
      HasWLP (Ideal.span (Set.range F))

lemma weight_one_eq_sum_support (u : Fin 4 →₀ ℕ) :
    Finsupp.weight 1 u = ∑ t ∈ u.support, u t := by
  rw [Finsupp.weight_apply]
  simp [Finsupp.sum]

lemma linear_form_eq_sum {k : Type} [Field k] {p : MvPolynomial (Fin 4) k}
    (hp : p.IsHomogeneous 1) :
    p = ∑ j : Fin 4, C (coeff (Finsupp.single j 1) p) * X j := by
  ext u
  rw [coeff_sum]
  by_cases hu : Finsupp.weight 1 u = 1
  · have hex : ∃ j : Fin 4, u = Finsupp.single j 1 := by
      have hsum : ∑ t ∈ u.support, u t = 1 := by
        rwa [weight_one_eq_sum_support] at hu
      have hne : u.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum
        omega
      rcases hne with ⟨j, hj⟩
      have hjpos : 1 ≤ u j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
      have hjle : u j ≤ 1 := by
        have := Finset.single_le_sum (f := fun t => u t) (fun _ _ => Nat.zero_le _) hj
        omega
      have hjeq : u j = 1 := le_antisymm hjle hjpos
      refine ⟨j, ?_⟩
      ext t
      by_cases ht : t = j
      · subst ht; simp [hjeq]
      · have hzero_t : u t = 0 := by
          by_contra htnz
          have htm : t ∈ u.support := Finsupp.mem_support_iff.mpr htnz
          have hpair : ({j, t} : Finset (Fin 4)) ⊆ u.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hsum2 : u j + u t ≤ ∑ s ∈ u.support, u s := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => u s) hpair
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm ht)] at this
            exact this
          have htpos : 1 ≤ u t := Nat.succ_le_of_lt (Nat.pos_of_ne_zero htnz)
          omega
        rw [hzero_t, Finsupp.single_eq_of_ne ht]
    rcases hex with ⟨j, rfl⟩
    rw [Finset.sum_eq_single j]
    · simp [coeff_C_mul, coeff_X]
    · intro b _ hbj
      have hne : Finsupp.single b (1 : ℕ) ≠ Finsupp.single j (1 : ℕ) := by
        intro h
        have := congrArg (fun f : Fin 4 →₀ ℕ => f b) h
        simp [hbj] at this
      simp [coeff_C_mul, coeff_X, hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · have hzero : coeff u p = 0 := by
      by_contra hne
      exact hu (hp hne)
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hne : Finsupp.single j (1 : ℕ) ≠ u := by
      intro h
      apply hu
      rw [← h, weight_one_eq_sum_support]
      simp
    simp [coeff_C_mul, coeff_X, hne]

lemma d_eq_one_hasWLP {k : Type} [Field k]
    (F : Fin 4 → MvPolynomial (Fin 4) k)
    (hF : ∀ i, F i ∈ homogeneousSubmodule (Fin 4) k 1)
    (hfd : FiniteDimensional k (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range F))) :
    HasWLP (Ideal.span (Set.range F)) := by
  set I : Ideal (MvPolynomial (Fin 4) k) := Ideal.span (Set.range F)
  let M : Matrix (Fin 4) (Fin 4) k := fun i j => coeff (Finsupp.single j 1) (F i)
  have hFeq : ∀ i, F i = ∑ j : Fin 4, C (M i j) * X j := fun i => linear_form_eq_sum (hF i)
  have hMinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hMv : ∀ i, ∑ j : Fin 4, M i j * v j = 0 := fun i => congrFun hv i
    let φ : MvPolynomial (Fin 4) k →ₐ[k] Polynomial k :=
      aeval (fun j : Fin 4 => Polynomial.C (v j) * Polynomial.X)
    have hIker : I ≤ RingHom.ker φ.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change φ (F i) = 0
      rw [hFeq i, map_sum]
      have hterm : ∀ j : Fin 4, φ (C (M i j) * X j) = Polynomial.C (M i j * v j) * Polynomial.X := by
        intro j
        simp only [φ, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
          Polynomial.smul_eq_C_mul, mul_one, mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hMv i, map_zero, zero_mul]
    let ψ : (MvPolynomial (Fin 4) k ⧸ I) →ₐ[k] Polynomial k :=
      Ideal.Quotient.liftₐ I φ (fun a ha => hIker ha)
    have hj0 : ∃ j₀ : Fin 4, v j₀ ≠ 0 := Function.ne_iff.mp hv0
    rcases hj0 with ⟨j₀, hvj₀⟩
    have hsurj : Function.Surjective ψ := by
      intro q
      refine ⟨Ideal.Quotient.mk I (q.eval₂ MvPolynomial.C (C (v j₀)⁻¹ * X j₀)), ?_⟩
      change φ (q.eval₂ MvPolynomial.C (C (v j₀)⁻¹ * X j₀)) = q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [Polynomial.eval₂_add, map_add, ih₁, ih₂]
      | monomial m a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, φ, aeval_C, aeval_X,
          Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hvj₀, map_one, one_mul,
          Polynomial.C_mul_X_pow_eq_monomial]
    have hfinPoly : FiniteDimensional k (Polynomial k) :=
      Module.Finite.of_surjective ψ.toLinearMap hsurj
    have hinf : ¬ FiniteDimensional k (Polynomial k) := by
      intro hfin
      let f : ℕ → Polynomial k := fun n => Polynomial.X ^ n
      have hli : LinearIndependent k f := by
        rw [linearIndependent_iff']
        intro s c hc i hi
        have hcoeff := congrArg (fun p : Polynomial k => p.coeff i) hc
        simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
          smul_eq_mul, f, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
        rw [Finset.sum_eq_single i] at hcoeff
        · simpa using hcoeff
        · intro b _ hbi
          simp [Ne.symm hbi]
        · intro hi'
          exact absurd hi hi'
      have hle : Cardinal.aleph0 ≤ Module.rank k (Polynomial k) := by
        simpa using hli.cardinal_lift_le_rank
      have hlt : Module.rank k (Polynomial k) < Cardinal.aleph0 := Module.rank_lt_aleph0 k _
      exact not_lt_of_ge hle hlt
    exact hinf hfinPoly
  have hMunit : IsUnit M.det := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv0, hMv0⟩
    exact hv0 (hMinj (by simpa [Matrix.mulVecLin_apply] using hMv0))
  have hXmem : ∀ j : Fin 4, X j ∈ I := by
    intro j
    have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMunit
    have hsum : ∑ i : Fin 4, C (M⁻¹ j i) * F i = X j := by
      simp_rw [hFeq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin 4,
          ∑ i : Fin 4, C (M⁻¹ j i) * (C (M i l) * X l) = C ((M⁻¹ * M) j l) * X l := by
        intro l
        simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
      simp_rw [hinner, hMinv, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Ne.symm hlj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [← hsum]
    exact Ideal.sum_mem I fun i _ => I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  have hpiece_bot : ∀ t : ℕ, 1 ≤ t → piece I t = ⊥ := by
    intro t ht
    rw [Submodule.eq_bot_iff]
    rintro x ⟨p, hp, rfl⟩
    change Ideal.Quotient.mk I p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hpI : p ∈ I := by
      have hdecomp : p = ∑ u ∈ p.support, C (coeff u p) * monomial u (1 : k) := by
        ext u
        simp [coeff_sum, coeff_C_mul, coeff_monomial]
      rw [hdecomp]
      refine Ideal.sum_mem I fun u hu => I.mul_mem_left _ ?_
      have hdeg : Finsupp.weight 1 u = t := hp (mem_support_iff.mp hu)
      rw [weight_one_eq_sum_support] at hdeg
      have hne : u.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hdeg
        omega
      rcases hne with ⟨j, hj⟩
      have hjpos : 1 ≤ u j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
      have hsplit : u = Finsupp.single j 1 + (u - Finsupp.single j 1) := by
        ext l
        by_cases hl : l = j
        · subst hl; simp; omega
        · simp [Finsupp.single_eq_of_ne hl]
      have hmul : monomial u (1 : k) = X j * monomial (u - Finsupp.single j 1) (1 : k) := by
        rw [X, monomial_mul, mul_one, ← hsplit]
      rw [hmul]
      exact I.mul_mem_right _ (hXmem j)
    exact hpI
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  intro t
  have hbot : piece I (t + 1) = ⊥ := hpiece_bot (t + 1) (Nat.succ_pos t)
  have hfr1 : Module.finrank k (piece I (t + 1)) = 0 := by rw [hbot]; exact finrank_bot k _
  have hmap : (piece I t).map (LinearMap.mulLeft k (Ideal.Quotient.mk I (0 : MvPolynomial (Fin 4) k))) = ⊥ := by
    rw [map_zero, Submodule.eq_bot_iff]
    rintro _ ⟨y, _, rfl⟩
    simp
  rw [hmap, hfr1, finrank_bot, Nat.min_zero]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2212_09890.main := by
  intro h1 h2 k _ _ _ d hd F hF hfd
  by_cases hd1 : d = 1
  · subst hd1
    exact d_eq_one_hasWLP F hF hfd
  · by_cases hd5 : d ≤ 5
    · exact h1 k d (by omega) hd5 F hF hfd
    · exact h2 k d (by omega) F hF hfd

end OMA.R_arxiv_2212_09890_R2
