import OMAStatements.S_wp_stable_field_conjecture

/-!
Reduce separable closure to two surjectivity questions on finite separable
extensions. In the multiplicative question only primes for which the base
field already contains a primitive root of unity are needed.

Take the least prime occurring in any finite Galois group over the base.
The cyclotomic action has degree strictly smaller than this prime. On the
fixed field of a prime order automorphism we then obtain a missing value
of one of the two maps by explicit weighted sums of conjugates.
-/

namespace OMA.R_wp_stable_field_conjecture_R3

open OMA.S_wp_stable_field_conjecture Polynomial IntermediateField

/-- Surjectivity of the additive polynomial in positive characteristic. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K], IsStableField K →
    ∀ (p : ℕ), p.Prime → CharP K p →
    ∀ (F : Type) [Field F] [Algebra K F] [FiniteDimensional K F]
      [Algebra.IsSeparable K F], Function.Surjective (fun x : F => x ^ p - x)

/-- Divisibility at primes with a full set of roots of unity in the base. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K], IsStableField K →
    ∀ (p : ℕ), p.Prime → (∃ z : K, IsPrimitiveRoot z p) →
    ∀ (F : Type) [Field F] [Algebra K F] [FiniteDimensional K F]
      [Algebra.IsSeparable K F], Function.Surjective (fun x : F => x ^ p)

variable {K E : Type} [Field K] [Field E] [Algebra K E] {p : ℕ}

private def Occurs (K : Type) [Field K] (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : IsGalois K L), p ∣ Nat.card (L ≃ₐ[K] L)

private lemma in_base [FiniteDimensional K E] [IsGalois K E]
    (h : Nat.card (E ≃ₐ[K] E) = 1) (x : E) : ∃ y : K, algebraMap K E y = x := by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  apply (mem_bot (F := K) (E := E)).mp
  apply (IsGalois.mem_bot_iff_fixed (F := K) x).mpr
  intro f
  rw [Subsingleton.elim f 1, AlgEquiv.one_apply]

private lemma occurrence (h : ¬ IsSepClosed K) : ∃ p, Occurs K p := by
  by_contra hex
  apply h
  constructor
  intro f hf
  let L := f.SplittingField
  let : IsGalois K L := IsGalois.of_separable_splitting_field hf
  have hc : Nat.card (L ≃ₐ[K] L) = 1 := by
    by_contra hn
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
    exact hex ⟨q, hq, L, inferInstance, inferInstance, inferInstance, inferInstance, hd⟩
  exact Splits.of_splits_map (algebraMap K L) (SplittingField.splits f)
    (fun x _ => in_base hc x)

private lemma cyclo_bound (hp : p.Prime) [NeZero p] [IsCyclotomicExtension {p} K E] :
    Nat.card (E ≃ₐ[K] E) < p := by
  classical
  let z := IsCyclotomicExtension.zeta p K E
  have hz : IsPrimitiveRoot z p := IsCyclotomicExtension.zeta_spec p K E
  have hex (f : E ≃ₐ[K] E) : ∃ i : Fin (p - 1), z ^ (i.val + 1) = f z := by
    obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one (ξ := f z)
      (by rw [← map_pow, hz.pow_eq_one, map_one])
    have hi0 : i ≠ 0 := by
      intro h
      rw [h, pow_zero] at he
      exact hz.ne_one hp.one_lt (f.injective (he.symm.trans (map_one f).symm))
    exact ⟨⟨i - 1, by omega⟩, by simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)] using he⟩
  choose index hindex using hex
  have inj : Function.Injective index := by
    intro f g h
    have he : f z = g z := by rw [← hindex f, h, hindex]
    apply AlgEquiv.ext
    intro x
    have hs : Algebra.adjoin K {b : E | ∃ n ∈ ({p} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} ≤
        f.toAlgHom.equalizer g.toAlgHom := by
      apply Algebra.adjoin_le
      rintro b ⟨n, hn, _, hb⟩
      rw [Set.mem_singleton_iff] at hn
      subst n
      obtain ⟨i, _, rfl⟩ := hz.eq_pow_of_pow_eq_one hb
      change f (z ^ i) = g (z ^ i)
      rw [map_pow, map_pow, he]
    exact hs (IsCyclotomicExtension.adjoin_roots (S := {p}) (A := K) x)
  have ht := Nat.card_le_card_of_injective index inj
  rw [Nat.card_fin] at ht
  have := hp.pos
  omega

private lemma primitive (hp : p.Prime) (hmin : ∀ q, Occurs K q → p ≤ q)
    (hc : (p : K) ≠ 0) : ∃ z : K, IsPrimitiveRoot z p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p : K) := ⟨hc⟩
  let L := CyclotomicField p K
  let : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {p} K L
  let : IsGalois K L := IsCyclotomicExtension.isGalois {p} K L
  have h : Nat.card (L ≃ₐ[K] L) = 1 := by
    by_contra hn
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
    have hl := hmin q ⟨hq, L, inferInstance, inferInstance, inferInstance, inferInstance, hd⟩
    exact (cyclo_bound (K := K) (E := L) hp).not_ge
      (hl.trans (Nat.le_of_dvd Nat.card_pos hd))
  obtain ⟨z, hz⟩ := in_base h (IsCyclotomicExtension.zeta p K L)
  refine ⟨z, IsPrimitiveRoot.of_map_of_injective ?_ (algebraMap K L).injective⟩
  rw [hz]
  exact IsCyclotomicExtension.zeta_spec p K L

private lemma weighted_ne (σ : E ≃ₐ[K] E) (ho : orderOf σ = p) (hp : p.Prime)
    (w : ℕ → E) (hw : w 0 = 1) :
    ∃ a : E, ∑ i ∈ Finset.range p, w i * (σ ^ i) a ≠ 0 := by
  let f : Fin p → E →ₐ[K] E := fun i => (σ ^ i.val).toAlgHom
  have hinj : Function.Injective f := by
    intro i j h
    have he : σ ^ i.val = σ ^ j.val := AlgEquiv.ext fun x =>
      congrArg (fun u : E →ₐ[K] E => u x) h
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (x := σ) (show i.val < orderOf σ by rw [ho]; exact i.isLt)
      (show j.val < orderOf σ by rw [ho]; exact j.isLt) he
  have hli := (linearIndependent_algHom_toLinearMap K E E).comp f hinj
  by_contra! h
  have hs : ∑ i : Fin p, w i.val • (f i).toLinearMap = 0 := by
    ext a
    rw [LinearMap.sum_apply]
    change ∑ i : Fin p, w i.val * (σ ^ i.val) a = 0
    exact (Fin.sum_univ_eq_sum_range (fun i => w i * (σ ^ i) a) p).trans (h a)
  have hc := Fintype.linearIndependent_iff.mp hli (fun i => w i.val) hs ⟨0, hp.pos⟩
  exact one_ne_zero (hw.symm.trans hc)

private lemma rotate (σ : E ≃ₐ[K] E) (ho : orderOf σ = p) (a : E)
    (w : ℕ → E) (hw : w p = w 0) :
    ∑ i ∈ Finset.range p, w (i+1) * σ ((σ ^ i) a) =
    ∑ i ∈ Finset.range p, w i * (σ ^ i) a := by
  have h := Finset.sum_range_sub (fun i => w i * (σ ^ i) a) p
  have he : σ ^ p = 1 := ho ▸ pow_orderOf_eq_one σ
  simp only [Finset.sum_sub_distrib, hw, he, pow_zero, sub_self, pow_succ',
    AlgEquiv.mul_apply] at h
  exact sub_eq_zero.mp h

private lemma translate (σ : E ≃ₐ[K] E) (ho : orderOf σ = p) (hp : p.Prime)
    [CharP E p] : ∃ x : E, σ x = x + 1 := by
  obtain ⟨a, ha⟩ := weighted_ne σ ho hp (fun _ => 1) rfl
  simp only [one_mul] at ha
  let t := ∑ i ∈ Finset.range p, (σ ^ i) a
  let s := ∑ i ∈ Finset.range p, (i : E) * (σ ^ i) a
  have ht : σ t = t := by
    simpa only [t, map_sum, one_mul] using rotate σ ho a (fun _ => 1) rfl
  have hs : σ s + σ t = s := by
    have h := rotate σ ho a (fun i => (i : E)) (by simp)
    simpa only [s, t, map_sum, map_mul, map_natCast, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, Finset.sum_add_distrib] using h
  rw [ht] at hs
  refine ⟨-s / t, ?_⟩
  rw [map_div₀, map_neg, ht, eq_sub_of_add_eq hs]
  change t ≠ 0 at ha
  field_simp
  ring

private lemma eigen (σ : E ≃ₐ[K] E) (ho : orderOf σ = p) (hp : p.Prime)
    {z : E} (hz : IsPrimitiveRoot z p) (hf : σ z = z) :
    ∃ x : E, x ≠ 0 ∧ z * σ x = x := by
  obtain ⟨a, ha⟩ := weighted_ne σ ho hp (fun i => z ^ i) (pow_zero _)
  refine ⟨_, ha, ?_⟩
  have h := rotate σ ho a (fun i => z ^ i) (by rw [hz.pow_eq_one, pow_zero])
  simp only [map_sum, map_mul, map_pow, hf, Finset.mul_sum, ← mul_assoc]
  simpa only [pow_succ', ← mul_assoc] using h

private lemma fixed (σ : E ≃ₐ[K] E) {x : E} (h : σ x = x) :
    x ∈ fixedField (Subgroup.zpowers σ) := by
  rw [mem_fixedField_iff]
  exact fun _ hg => (Subgroup.zpowers_le.mpr
    (show σ ∈ MulAction.stabilizer (E ≃ₐ[K] E) x from h)) hg

private lemma frobenius_fixed (hp : p.Prime) [CharP E p] (σ : E ≃ₐ[K] E)
    {x : E} (hx : x ^ p = x) : σ x = x := by
  let : Fact p.Prime := ⟨hp⟩
  let i := ZMod.castHom (dvd_refl p) E
  have hsplit : (X ^ p - X : (ZMod p)[X]).Splits := by
    simpa [ZMod.card] using FiniteField.splits_X_pow_card_sub_X p (K := ZMod p)
  have hn : (X ^ p - X : (ZMod p)[X]) ≠ 0 := by
    intro h
    have he := congrArg natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at he
    exact hp.ne_one he
  have hr : ((X ^ p - X : (ZMod p)[X]).map i).IsRoot x := by
    simp [IsRoot.def, hx]
  obtain ⟨a, rfl⟩ := hsplit.mem_range_of_isRoot hn hr
  rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]

private lemma additive_obstruction (hp : p.Prime) [CharP E p] (σ : E ≃ₐ[K] E)
    (ho : orderOf σ = p) :
    ¬ Function.Surjective (fun x : fixedField (Subgroup.zpowers σ) => x ^ p - x) := by
  let : Fact p.Prime := ⟨hp⟩
  intro hs
  obtain ⟨x, hx⟩ := translate σ ho hp
  have hm : σ (x ^ p - x) = x ^ p - x := by
    rw [map_sub, map_pow, hx, add_pow_char, one_pow]
    ring
  obtain ⟨y, hy⟩ := hs ⟨_, fixed σ hm⟩
  have he : (y : E) ^ p - y = x ^ p - x :=
    congrArg (fun t : fixedField (Subgroup.zpowers σ) => (t : E)) hy
  have hf := (mem_fixedField_iff _ _).mp y.property σ (Subgroup.mem_zpowers σ)
  have hd : (x - (y : E)) ^ p = x - (y : E) := by
    rw [sub_pow_char]
    linear_combination -he
  have h := frobenius_fixed hp σ hd
  rw [map_sub, hf, hx] at h
  exact one_ne_zero (add_left_cancel (show x + 1 = x + 0 by
    rw [add_zero]; exact sub_left_inj.mp h))

private lemma multiplicative_obstruction (hp : p.Prime) (σ : E ≃ₐ[K] E)
    (ho : orderOf σ = p) {u : K} (hu : IsPrimitiveRoot u p) :
    ¬ Function.Surjective (fun x : fixedField (Subgroup.zpowers σ) => x ^ p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let z := algebraMap K E u
  have hz : IsPrimitiveRoot z p := hu.map_of_injective (algebraMap K E).injective
  have hf : σ z = z := σ.commutes u
  intro hs
  obtain ⟨x, hn, hx⟩ := eigen σ ho hp hz hf
  have hm : σ (x ^ p) = x ^ p := by
    have h := congrArg (fun a : E => a ^ p) hx
    rw [map_pow]
    simpa only [mul_pow, hz.pow_eq_one, one_mul] using h
  obtain ⟨y, hy⟩ := hs ⟨_, fixed σ hm⟩
  have he : (y : E) ^ p = x ^ p :=
    congrArg (fun t : fixedField (Subgroup.zpowers σ) => (t : E)) hy
  have hyf := (mem_fixedField_iff _ _).mp y.property σ (Subgroup.mem_zpowers σ)
  have hd : ((y : E) / x) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero p hn)]
  obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hd
  have hne : z ^ i ≠ 0 := pow_ne_zero _ (hz.isUnit hp.ne_zero).ne_zero
  have hprod := (eq_div_iff hn).mp hi
  have hh := congrArg σ hprod
  rw [map_mul, map_pow, hf, hyf, ← hprod] at hh
  rw [mul_left_cancel₀ hne hh] at hx
  exact hz.ne_one hp.one_lt (mul_right_cancel₀ hn (hx.trans (one_mul x).symm))

theorem main : H1 → H2 → type_of% @OMA.S_wp_stable_field_conjecture.main := by
  classical
  intro h1 h2 K _ hi hs
  by_contra h
  have hex := occurrence h
  let p := Nat.find hex
  have hmin : ∀ q, Occurs K q → p ≤ q := fun _ hq => Nat.find_min' hex hq
  obtain ⟨hp, E, _, _, _, _, hd⟩ := (show Occurs K p from Nat.find_spec hex)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, ho⟩ := exists_prime_orderOf_dvd_card' p hd
  let F := fixedField (Subgroup.zpowers σ)
  by_cases hc : (p : K) = 0
  · have hK := (CharP.charP_iff_prime_eq_zero hp).mpr hc
    have : CharP E p := CharP.of_ringHom_of_ne_zero (algebraMap K E) p hp.ne_zero
    exact additive_obstruction hp σ ho (h1 K hs p hp hK F)
  · obtain ⟨u, hu⟩ := primitive hp hmin hc
    exact multiplicative_obstruction hp σ ho hu (h2 K hs p hp ⟨u, hu⟩ F)

end OMA.R_wp_stable_field_conjecture_R3
