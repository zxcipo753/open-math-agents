import OMAStatements.S_arxiv_2408_13477

/-!
# Bounding stable primes by a single iterate

At a fixed depth count the automorphisms transitive on the roots. Requiring
separability prevents a repeated factor from disappearing in the root set.
The depth may depend on the error tolerance, but is fixed before taking
the limit over prime ideals.
-/

namespace OMA.R_arxiv_2408_13477_R1

open OMA.S_arxiv_2408_13477 Polynomial Filter NumberField
open scoped Topology nonZeroDivisors

/-- Fixed-level distribution of irreducible reductions. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : K[X]) (c : 𝓞 K)
    (g : Polynomial (𝓞 K)), c ≠ 0 →
    g.map (algebraMap (𝓞 K) K) = C (algebraMap (𝓞 K) K c) * f →
    ∀ n : ℕ, Tendsto (fun B : ℕ =>
      (Nat.card {P : primeIdealsBelow K B // ∃ hP : P.val.IsMaximal, P.val ≠ ⊥ ∧ c ∉ P.val ∧
        letI : P.val.IsMaximal := hP
        letI := Ideal.Quotient.field P.val
        let q := C ((Ideal.Quotient.mk P.val c)⁻¹) * g.map (Ideal.Quotient.mk P.val)
        q.natDegree = f.natDegree ∧ Irreducible (polynomialIterate q (n + 1))} : ℝ) /
      Nat.card (primeIdealsBelow K B)) atTop (𝓝 ((let q := polynomialIterate f (n + 1)
      (Nat.card {σ : q.Gal // 0 < q.natDegree ∧ q.Separable ∧
        ∀ x ∈ q.rootSet q.SplittingField, ∀ y ∈ q.rootSet q.SplittingField,
          ∃ m : ℕ, (σ ^ m) x = y} : ℝ) / Nat.card q.Gal)))

/-- Arbitrarily small full-orbit proportions along the tower. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : K[X]), HasWanderingCriticalPoint f →
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (let q := polynomialIterate f (n + 1)
      (Nat.card {σ : q.Gal // 0 < q.natDegree ∧ q.Separable ∧
        ∀ x ∈ q.rootSet q.SplittingField, ∀ y ∈ q.rootSet q.SplittingField,
          ∃ m : ℕ, (σ ^ m) x = y} : ℝ) / Nat.card q.Gal) < ε

lemma boundedPrimes (K : Type) [Field K] [NumberField K] (B : ℕ) :
    Finite (primeIdealsBelow K B) := by
  apply Set.finite_coe_iff.mpr
  apply (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) B).subset
  intro P hP
  exact hP.2.2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_13477.main := by
  intro distribution small K _ _ f wandering
  let g := IsLocalization.integerNormalization (𝓞 K)⁰ f
  obtain ⟨c, hc, hg⟩ := IsLocalization.integerNormalization_spec (𝓞 K)⁰ f
  have nz := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have model : g.map (algebraMap (𝓞 K) K) = C (algebraMap (𝓞 K) K c) * f := by
    refine hg.trans ?_
    ext i
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul]
    exact Algebra.smul_def c (f.coeff i)
  refine ⟨c, g, nz, model, tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall fun B => ha.trans_le (by positivity), ?_⟩⟩
  intro ε hε
  obtain ⟨n, hn⟩ := small K f wandering ε hε
  filter_upwards [(distribution K f c g nz model n).eventually_lt tendsto_const_nhds hn] with B hB
  let := boundedPrimes K B
  let emb : {P : primeIdealsBelow K B // IsStableAt f c g P.val} →
      {P : primeIdealsBelow K B // ∃ hP : P.val.IsMaximal, P.val ≠ ⊥ ∧ c ∉ P.val ∧
        letI : P.val.IsMaximal := hP
        letI := Ideal.Quotient.field P.val
        let q := C ((Ideal.Quotient.mk P.val c)⁻¹) * g.map (Ideal.Quotient.mk P.val)
        q.natDegree = f.natDegree ∧ Irreducible (polynomialIterate q (n + 1))} := fun P =>
    ⟨P.val, by
      obtain ⟨hp, hne, hc', hd, hi⟩ := P.property
      exact ⟨hp, hne, hc', hd, hi n⟩⟩
  have inj : Function.Injective emb := by
    intro P Q he
    apply Subtype.ext
    have eq := congrArg Subtype.val he
    exact eq
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective emb inj)) (by positivity)) hB

end OMA.R_arxiv_2408_13477_R1
