import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

/-!
# Prime divisors of element orders in a least counterexample

Conjugation realizes the whole automorphism group of a cyclic subgroup.
For each prime divisor q this produces an element of order divisible by q - 1.
If an odd prime p divides the group order only once, the centralizer of an
element of order p limits every element order divisible by p to p, 2p or 3p.
In particular p can divide q - 1 only at q = 2p + 1.

The local lemmas through normalizer surjectivity are adapted from
reductions/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.lean.
Induction here ranges over all finite groups, with no solvability assumption.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1_H2_R2

open ConjugacyClassSizes

section Basic

variable {G : Type*} [Group G]

/-- Orbit–stabiliser for conjugacy classes: `|g^G| · |C_G(g)| = |G|`. -/
theorem conjClassCard_mk_mul_card_centralizer (g : G) :
    conjClassCard (ConjClasses.mk g) * Nat.card (Subgroup.centralizer ({g} : Set G)) =
      Nat.card G := by
  rw [conjClassCard, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    ← ConjAct.orbit_eq_carrier_conjClasses,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) g),
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.card_congr ConjAct.toConjAct.symm.toEquiv

/-- In a group with pairwise distinct class sizes, two elements whose centralisers have the same
order are conjugate. -/
theorem isConj_of_card_centralizer_eq [Fintype G] (h : HasDistinctConjClassSizes G) {x y : G}
    (hxy : Nat.card (Subgroup.centralizer ({x} : Set G)) =
      Nat.card (Subgroup.centralizer ({y} : Set G))) : IsConj x y := by
  rw [← ConjClasses.mk_eq_mk_iff_isConj]
  apply h
  have hx := conjClassCard_mk_mul_card_centralizer x
  have hy := conjClassCard_mk_mul_card_centralizer y
  have hpos : 0 < Nat.card (Subgroup.centralizer ({y} : Set G)) := Nat.card_pos
  rw [hxy] at hx
  exact Nat.eq_of_mul_eq_mul_right hpos (hx.trans hy.symm)

/-- Elements generating the same cyclic subgroup have the same centraliser. -/
theorem centralizer_singleton_eq_of_zpowers_eq {x y : G}
    (hxy : Subgroup.zpowers x = Subgroup.zpowers y) :
    Subgroup.centralizer ({x} : Set G) = Subgroup.centralizer {y} := by
  rw [← Subgroup.centralizer_closure {x}, ← Subgroup.centralizer_closure {y},
    ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure, hxy]

/-- Elements generating the same cyclic subgroup are conjugate. -/
theorem isConj_of_zpowers_eq [Fintype G] (h : HasDistinctConjClassSizes G) {x y : G}
    (hxy : Subgroup.zpowers x = Subgroup.zpowers y) : IsConj x y :=
  isConj_of_card_centralizer_eq h (by rw [centralizer_singleton_eq_of_zpowers_eq hxy])
/-- The centraliser of a product of two commuting elements of coprime orders is the intersection
of the two centralisers. -/
theorem centralizer_mul_of_commute_of_coprime {x y : G} (hc : Commute x y)
    (hco : (orderOf x).Coprime (orderOf y)) :
    Subgroup.centralizer ({x * y} : Set G) =
      Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} := by
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hco.symm
  obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime hco
  have hx : ((x * y) ^ orderOf y) ^ k = x := by
    rw [hc.mul_pow, pow_orderOf_eq_one, mul_one, hk]
  have hy : ((x * y) ^ orderOf x) ^ l = y := by
    rw [hc.mul_pow, pow_orderOf_eq_one, one_mul, hl]
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    have hg' : Commute g (x * y) := hg
    exact ⟨hx ▸ ((hg'.pow_right _).pow_right _).eq, hy ▸ ((hg'.pow_right _).pow_right _).eq⟩
  · rintro ⟨h1, h2⟩
    exact (Commute.mul_right h1 h2 : Commute g (x * y)).eq

/-- **Local anti-homogeneity.** Let `x` commute with `y` and `y'`, whose orders are coprime to the
order of `x`.  If `C(x) ∩ C(y)` and `C(x) ∩ C(y')` have the same order, then `y` and `y'` are
conjugate under the centraliser of `x`. -/
theorem exists_conj_of_card_centralizer_inf_eq [Fintype G] (h : HasDistinctConjClassSizes G)
    {x y y' : G} (hxy : Commute x y) (hxy' : Commute x y')
    (hco : (orderOf x).Coprime (orderOf y)) (hco' : (orderOf x).Coprime (orderOf y'))
    (hcard : Nat.card ↥(Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y}) =
      Nat.card ↥(Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y'})) :
    ∃ c : G, c * x = x * c ∧ c * y * c⁻¹ = y' := by
  have hconj : IsConj (x * y) (x * y') := isConj_of_card_centralizer_eq h (by
    rw [centralizer_mul_of_commute_of_coprime hxy hco,
      centralizer_mul_of_commute_of_coprime hxy' hco', hcard])
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hpow : c * (x * y) ^ (orderOf y * orderOf y') * c⁻¹ =
      (x * y') ^ (orderOf y * orderOf y') := by
    rw [← hc, conj_pow]
  have e1 : (x * y) ^ (orderOf y * orderOf y') = x ^ (orderOf y * orderOf y') := by
    rw [hxy.mul_pow, pow_mul y, pow_orderOf_eq_one, one_pow, mul_one]
  have e2 : (x * y') ^ (orderOf y * orderOf y') = x ^ (orderOf y * orderOf y') := by
    rw [hxy'.mul_pow, mul_comm (orderOf y), pow_mul y', pow_orderOf_eq_one, one_pow, mul_one]
  rw [e1, e2] at hpow
  have hco2 : (orderOf y * orderOf y').Coprime (orderOf x) :=
    Nat.Coprime.mul_left hco.symm hco'.symm
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hco2
  have hcx : Commute c (x ^ (orderOf y * orderOf y')) := mul_inv_eq_iff_eq_mul.mp hpow
  have hcx' : Commute c x := hk ▸ hcx.pow_right k
  refine ⟨c, hcx'.eq, ?_⟩
  have h1 : c * y * c⁻¹ = (c * x * c⁻¹)⁻¹ * (c * (x * y) * c⁻¹) := by group
  have h2 : c * x * c⁻¹ = x := by rw [hcx'.eq]; group
  rw [h1, hc, h2]; group

private theorem card_centralizer_subgroup {G : Type*} [Group G] (H : Subgroup G) (y : H) :
    Nat.card (Subgroup.centralizer ({y} : Set H)) =
      Nat.card ↥(H ⊓ Subgroup.centralizer ({(y : G)} : Set G)) := by
  apply Nat.card_congr
  exact
    { toFun := fun z => ⟨z.1.1, z.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp z.2))⟩
      invFun := fun z => ⟨⟨z.1, z.property.1⟩, Subgroup.mem_centralizer_singleton_iff.mpr
          (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp z.property.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Two elements of the centralizer whose orders are coprime to that of `x` are conjugate
in the centralizer whenever their centralizers there have the same size. -/
theorem isConj_in_centralizer_of_coprime {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x : G} {y z : Subgroup.centralizer ({x} : Set G)}
    (hy : (orderOf x).Coprime (orderOf y)) (hz : (orderOf x).Coprime (orderOf z))
    (hc : Nat.card (Subgroup.centralizer {y}) = Nat.card (Subgroup.centralizer {z})) :
    IsConj y z := by
  have hxy := (Subgroup.mem_centralizer_singleton_iff.mp y.2).symm
  have hxz := (Subgroup.mem_centralizer_singleton_iff.mp z.2).symm
  rw [card_centralizer_subgroup, card_centralizer_subgroup] at hc
  rw [Subgroup.orderOf_mk] at hy hz
  obtain ⟨c, hcx, hcy⟩ := exists_conj_of_card_centralizer_inf_eq h hxy hxz hy hz hc
  exact isConj_iff.mpr ⟨⟨c, Subgroup.mem_centralizer_singleton_iff.mpr hcx⟩, Subtype.ext hcy⟩

private theorem card_centralizer_equiv {C D : Type*} [Group C] [Group D] (e : C ≃* D) (y : C) :
    Nat.card (Subgroup.centralizer {y}) = Nat.card (Subgroup.centralizer {e y}) := by
  apply Nat.card_congr
  apply e.toEquiv.subtypeEquiv
  intro c
  simp only [Subgroup.mem_centralizer_singleton_iff]
  change c * y = y * c ↔ e c * e y = e y * e c
  rw [← map_mul, ← map_mul, e.injective.eq_iff]

private theorem card_centralizer_one_prod {A B : Type*} [Group A] [Group B] (b : B) :
    Nat.card (Subgroup.centralizer ({(1,b)} : Set (A × B))) =
      Nat.card A * Nat.card (Subgroup.centralizer {b}) := by
  have h : Subgroup.centralizer ({(1,b)} : Set (A × B)) = (⊤ : Subgroup A).prod
      (Subgroup.centralizer {b}) := by
    ext v
    rw [Subgroup.mem_prod]
    simp [Subgroup.mem_centralizer_singleton_iff, Prod.ext_iff]
  rw [h, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top]

/-- A direct factor of the centralizer of `x` whose order is coprime to the order of
`x` inherits distinct conjugacy class sizes. -/
theorem hasDistinctConjClassSizes_centralizer_factor {G A B : Type*}
    [Group G] [Fintype G] [Group A] [Group B] [Fintype B]
    (h : HasDistinctConjClassSizes G) {x : G}
    (e : A × B ≃* Subgroup.centralizer ({x} : Set G))
    (hco : (orderOf x).Coprime (Nat.card B)) : HasDistinctConjClassSizes B := by
  classical
  intro u v huv
  obtain ⟨a, rfl⟩ := Quotient.exists_rep u
  obtain ⟨b, rfl⟩ := Quotient.exists_rep v
  change conjClassCard (ConjClasses.mk a) = conjClassCard (ConjClasses.mk b) at huv
  change ConjClasses.mk a = ConjClasses.mk b
  have ha := conjClassCard_mk_mul_card_centralizer a
  have hb := conjClassCard_mk_mul_card_centralizer b
  rw [huv] at ha
  have hab := Nat.eq_of_mul_eq_mul_left (show 0 < conjClassCard (ConjClasses.mk b) by
    change 0 < Nat.card _
    have : Nonempty (ConjClasses.mk b).carrier := ⟨⟨b, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    exact Nat.card_pos) (ha.trans hb.symm)
  have hcop (t : B) : (orderOf x).Coprime (orderOf (e (1,t))) := by
    rw [e.orderOf_eq, Prod.orderOf, orderOf_one, Nat.lcm_one_left]
    exact hco.coprime_dvd_right (orderOf_dvd_natCard t)
  have hcard (t : B) : Nat.card (Subgroup.centralizer {e (1,t)}) =
      Nat.card A * Nat.card (Subgroup.centralizer {t}) :=
    (card_centralizer_equiv e (1,t)).symm.trans (card_centralizer_one_prod t)
  have hc := isConj_in_centralizer_of_coprime h (hcop a) (hcop b) (by rw [hcard, hcard, hab])
  obtain ⟨w, hw⟩ := isConj_iff.mp hc
  have hw' := congrArg (fun c => (e.symm c).2) hw
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, Prod.snd_mul, Prod.snd_inv] at hw'
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(e.symm w).2, hw'⟩)

/-- If the subgroup generated by `x` is Hall in its centralizer, a complement inherits
distinct conjugacy class sizes from the ambient group. -/
theorem exists_ah_complement_in_centralizer {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x : G} {m : ℕ}
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = orderOf x * m)
    (hco : (orderOf x).Coprime m) :
    ∃ B : Subgroup (Subgroup.centralizer ({x} : Set G)), Nat.card B = m ∧
      @HasDistinctConjClassSizes B _ (Fintype.ofFinite B) := by
  classical
  let C := Subgroup.centralizer ({x} : Set G)
  let z : C := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let Z := Subgroup.zpowers z
  have hZ : Nat.card Z = orderOf x := by rw [Nat.card_zpowers, Subgroup.orderOf_mk]
  have hcent : Z ≤ Subgroup.center C := Subgroup.zpowers_le.mpr (by
    apply Subgroup.mem_center_iff.mpr
    intro c
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp c.2))
  have : Z.Normal := ⟨fun a ha c => by
    have hca := Subgroup.mem_center_iff.mp (hcent ha) c
    rwa [hca, mul_inv_cancel_right]⟩
  have hidx : Z.index = m := Nat.eq_of_mul_eq_mul_left (orderOf_pos x) (by
    rw [← hZ, Z.card_mul_index, hZ]; exact hc)
  obtain ⟨B, hB⟩ := Subgroup.exists_right_complement'_of_coprime
    (N := Z) (by rwa [hZ, hidx])
  have hBm := hB.symm.index_eq_card.symm.trans hidx
  refine ⟨B, hBm, ?_⟩
  let f : Z × B →* C := Z.subtype.noncommCoprod B.subtype
    (fun a b => (Subgroup.mem_center_iff.mp (hcent a.2) b.1).symm)
  exact @hasDistinctConjClassSizes_centralizer_factor G Z B _ _ _ _ (Fintype.ofFinite B) h x
    (MulEquiv.ofBijective f hB)
    (hBm ▸ hco)

/-- In a minimal counterexample, whenever a nonidentity element generates a Hall subgroup
of its centralizer, its index there is one or six. -/
theorem centralizer_hall_index_eq_one_or_six {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) (ih : (∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
        Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
        Nonempty (K ≃* Equiv.Perm (Fin 3)))) {x : G} (hx : x ≠ 1)
    {m : ℕ} (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = orderOf x * m)
    (hco : (orderOf x).Coprime m) : m = 1 ∨ m = 6 := by
  obtain ⟨B, hBm, hB⟩ := exists_ah_complement_in_centralizer h hc hco
  classical
  let _ := Fintype.ofFinite B
  by_cases hm : m = 1
  · exact Or.inl hm
  have hmpos : 0 < m := hBm ▸ Nat.card_pos
  have : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hox : 1 < orderOf x := by
    have ho := orderOf_pos x
    have hn := mt orderOf_eq_one_iff.mp hx
    omega
  have hlt : Nat.card B < Nat.card G := by
    have hle := (Subgroup.centralizer ({x} : Set G)).card_le_card_group
    rw [hc] at hle
    rw [hBm]
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left hmpos hox) hle
  obtain ⟨e⟩ := ih B hlt hB
  right
  rw [← hBm, Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  decide

theorem card_centralizer_of_prime_order_of_sq_not_dvd {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) (ih : (∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
        Nat.card K < Nat.card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G := K) →
        Nonempty (K ≃* Equiv.Perm (Fin 3))))
    {p : ℕ} (hp : p.Prime) {x : G} (hx : orderOf x = p) (hsq : ¬p ^ 2 ∣ Nat.card G) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) = p ∨
      p.Coprime 6 ∧ Nat.card (Subgroup.centralizer ({x} : Set G)) = p * 6 := by
  let C := Subgroup.centralizer ({x} : Set G)
  let z : C := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hz : orderOf z = p := (Subgroup.orderOf_mk _ _).trans hx
  obtain ⟨m, hm⟩ := hz ▸ orderOf_dvd_natCard z
  have hco : p.Coprime m := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    apply hsq
    apply dvd_trans _ C.card_subgroup_dvd_card
    rw [hm, pow_two]
    exact Nat.mul_dvd_mul_left p hd)
  have hx1 : x ≠ 1 := by rintro rfl; simp_all [hp.ne_one.symm]
  rcases centralizer_hall_index_eq_one_or_six h ih hx1 (hx ▸ hm) (hx ▸ hco) with rfl | rfl
  · left
    simpa using hm
  · exact Or.inr ⟨hco, hm⟩

/-- Every automorphism of a cyclic subgroup of an ah-group is induced by conjugation
in its normalizer. -/
theorem normalizer_zpowers_surjective [Fintype G] (h : HasDistinctConjClassSizes G) (x : G) :
    Function.Surjective (Subgroup.zpowers x).normalizerMonoidHom := by
  let A := Subgroup.zpowers x
  let a : A := ⟨x, Subgroup.mem_zpowers x⟩
  have gen (y : A) : ∃ i : ℤ, a ^ i = y := by
    obtain ⟨i, hi⟩ := y.2
    exact ⟨i, Subtype.ext hi⟩
  intro e
  let z : G := e a
  have hgen : Subgroup.zpowers z = A := by
    refine le_antisymm (Subgroup.zpowers_le.mpr (e a).2) ?_
    intro y hy
    obtain ⟨i, hi⟩ := gen (e.symm ⟨y,hy⟩)
    exact ⟨i, congrArg Subtype.val (show (e a) ^ i = ⟨y,hy⟩ by
      rw [← map_zpow, hi, e.apply_symm_apply])⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_zpowers_eq h hgen.symm)
  have hgN : g ∈ Subgroup.normalizer (A : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = A
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (g * x * g⁻¹) = A
    rwa [hg]
  refine ⟨⟨g, hgN⟩, ?_⟩
  apply MulEquiv.ext
  intro y
  obtain ⟨i, rfl⟩ := gen y
  simp only [map_zpow]
  exact congrArg (fun b : A => b ^ i) (Subtype.ext hg)


end Basic

variable {G : Type} [Group G] [Fintype G]

theorem lift_units (h : HasDistinctConjClassSizes G) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ Nat.card G) : ∃ y : G, q - 1 ∣ orderOf y := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hd
  let A := Subgroup.zpowers x
  have ha : Nat.card A = q := (Nat.card_zpowers x).trans hx
  have : Fact (Nat.card A).Prime := ⟨ha.symm ▸ hq⟩
  let e := IsCyclic.mulAutMulEquiv A
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (Nat.card A))ˣ)
  obtain ⟨y, hy⟩ := normalizer_zpowers_surjective h x (e.symm u)
  have hv : orderOf (A.normalizerMonoidHom y) = q - 1 := by
    rw [hy, e.symm.orderOf_eq, hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ha, Nat.totient_prime hq]
  refine ⟨y.val, ?_⟩
  rw [Subgroup.orderOf_coe, ← hv]
  exact orderOf_map_dvd _ _

/-- If a prime occurs once, the order and centralizer of any element
whose order contains it are determined up to three possibilities. -/
theorem spectrum (h : HasDistinctConjClassSizes G)
    (ih : ∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
    Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
    Nonempty (K ≃* Equiv.Perm (Fin 3)))
    {p : ℕ} (hp : p.Prime) (hs : ¬ p ^ 2 ∣ Nat.card G)
    (y : G) (hy : p ∣ orderOf y) :
    orderOf y = p ∨
      (p.Coprime 6 ∧ (orderOf y = 2*p ∨ orderOf y = 3*p) ∧
       Nat.card (Subgroup.centralizer ({y} : Set G)) = orderOf y ∧
       ∃ x : G, orderOf x = p ∧ Nat.card (Subgroup.centralizer ({x} : Set G)) = 6*p) := by
  by_cases he : orderOf y = p
  · exact Or.inl he
  right
  let x := y ^ (orderOf y / p)
  have hx : orderOf x = p := orderOf_pow_orderOf_div (orderOf_pos y).ne' hy
  let C (z : G) := Subgroup.centralizer ({z} : Set G)
  have le : C y ≤ C x := by
    intro z hz
    have hc : Commute z y := Subgroup.mem_centralizer_singleton_iff.mp hz
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hc.pow_right _).eq
  have dy : orderOf y ∣ Nat.card (C y) := by
    rw [← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr
      (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  have dc := Subgroup.card_dvd_of_le le
  have ne : Nat.card (C y) ≠ Nat.card (C x) := by
    intro eq
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_card_centralizer_eq h (x := y) (y := x) eq)
    apply he
    rw [← hx, ← hg]
    exact ((MulAut.conj g).orderOf_eq y).symm
  rcases card_centralizer_of_prime_order_of_sq_not_dvd h ih hp hx hs with hc | ⟨co, hc⟩
  · exact (he (Nat.dvd_antisymm ((dy.trans dc).trans (dvd_of_eq hc)) hy)).elim
  change Nat.card (C x) = p * 6 at hc
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := dy
  have ab : a * b ∣ 6 := by
    rw [hb, ha, hc, Nat.mul_assoc] at dc
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos dc
  have a1 : a ≠ 1 := by intro e; apply he; rw [ha, e, mul_one]
  have ab6 : a * b ≠ 6 := by
    intro e
    apply ne
    rw [hb, ha, Nat.mul_assoc, e, hc]
  have small : (a = 2 ∨ a = 3) ∧ b = 1 := by
    have bound := Nat.le_of_dvd (by decide : 0 < 6) ab
    have pos := Nat.pos_of_dvd_of_pos ab (by decide : 0 < 6)
    have a0 : a ≠ 0 := by intro e; simp [e] at pos
    have b0 : b ≠ 0 := by intro e; simp [e] at pos
    have al := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero b0)
    have bl := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero a0)
    have test : ∀ i j : Fin 7, i.val * j.val ∣ 6 → i.val ≠ 1 → i.val * j.val ≠ 6 →
        (i.val = 2 ∨ i.val = 3) ∧ j.val = 1 := by decide
    exact test ⟨a, by omega⟩ ⟨b, by omega⟩ ab a1 ab6
  refine ⟨co, ?_, hb.trans (by rw [small.2, mul_one]), x, hx, hc.trans (Nat.mul_comm _ _)⟩
  rw [ha, Nat.mul_comm p a]
  exact small.1.imp (fun e => by rw [e]) (fun e => by rw [e])

theorem nine_of_six (h : HasDistinctConjClassSizes G)
    (ih : ∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
    Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
    Nonempty (K ≃* Equiv.Perm (Fin 3)))
    {p : ℕ} (hp : p.Prime) (co : p.Coprime 6) {x : G} (hx : orderOf x = p)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 6*p)
    (hs : ¬ p ^ 2 ∣ Nat.card G) :
    9 ∣ Nat.card G ∧
      ∃ w : G, orderOf w = 3*p ∧ Nat.card (Subgroup.centralizer ({w} : Set G)) = 3*p := by
  let C := Subgroup.centralizer ({x} : Set G)
  have hd : 3 ∣ Nat.card C := hc.symm ▸ dvd_mul_of_dvd_left (by decide : 3 ∣ 6) p
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 3 hd
  have hz' : orderOf (z : G) = 3 := (Subgroup.orderOf_coe z).trans hz
  constructor
  · by_contra hn
    have eq := (card_centralizer_of_prime_order_of_sq_not_dvd h ih Nat.prime_three hz' hn).resolve_right
      (fun e => (by decide : ¬ Nat.Coprime 3 6) e.1)
    have sub : Subgroup.zpowers x ≤ Subgroup.centralizer ({(z : G)} : Set G) :=
      Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp z.property).symm)
    have dv := Subgroup.card_dvd_of_le sub
    rw [Nat.card_zpowers, hx, eq] at dv
    exact hp.coprime_iff_not_dvd.mp co (dv.trans (by decide))
  · have comm : Commute (z : G) x := Subgroup.mem_centralizer_singleton_iff.mp z.property
    have ho : orderOf ((z : G) * x) = 3*p := by
      rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime, hz', hx]
      rw [hz', hx]
      exact (co.of_dvd_right (by decide : 3 ∣ 6)).symm
    have dv : p ∣ orderOf ((z : G) * x) := by rw [ho]; exact Nat.dvd_mul_left _ _
    rcases spectrum h ih hp hs _ dv with e | ⟨_, _, he, _⟩
    · have := hp.two_le
      omega
    · exact ⟨_, ho, he.trans ho⟩

/-- An odd prime occurring once cannot divide a predecessor except in
the indicated configuration of two self-centralizing cyclic subgroups
and a larger centralizer at their common prime. -/
theorem predecessor (h : HasDistinctConjClassSizes G)
    (ih : ∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
    Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
    Nonempty (K ≃* Equiv.Perm (Fin 3)))
    {p q : ℕ} (hp : p.Prime) (ho : Odd p) (hs : ¬ p ^ 2 ∣ Nat.card G)
    (hq : q.Prime) (hd : q ∣ Nat.card G) (hdp : p ∣ q - 1) :
    q = 2*p + 1 ∧ 5 ≤ p ∧ 9 ∣ Nat.card G ∧
      (∃ y : G, orderOf y = 2*p ∧ Nat.card (Subgroup.centralizer ({y} : Set G)) = 2*p) ∧
      (∃ w : G, orderOf w = 3*p ∧ Nat.card (Subgroup.centralizer ({w} : Set G)) = 3*p) ∧
      ∃ x : G, orderOf x = p ∧ Nat.card (Subgroup.centralizer ({x} : Set G)) = 6*p := by
  obtain ⟨y, hy⟩ := lift_units h hq hd
  have hq2 := hq.two_le
  have hp2 := hp.two_le
  have low := Nat.le_of_dvd (by omega : 0 < q - 1) hdp
  have oddq := hq.eq_two_or_odd
  have even : 2 ∣ q - 1 := by omega
  have evenY := even.trans hy
  obtain ⟨k, hk⟩ := ho
  rcases spectrum h ih hp hs y (hdp.trans hy) with he | ⟨co, hor, hc, x, hx, hcx⟩
  · omega
  have eq : orderOf y = 2*p := by omega
  have high := Nat.le_of_dvd (orderOf_pos y) hy
  have double := Nat.le_of_dvd (by omega : 0 < q - 1)
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ p by omega)).mul_dvd_of_dvd_of_dvd even hdp)
  have big : 5 ≤ p := by
    by_contra! lt
    have pp : p = 3 := by omega
    rw [pp] at co
    exact (by decide : ¬ Nat.Coprime 3 6) co
  obtain ⟨h9, hw⟩ := nine_of_six h ih hp co hx hcx hs
  exact ⟨by omega, big, h9, ⟨y, eq, hc.trans eq⟩, hw, x, hx, hcx⟩

/-- Every odd prime dividing a predecessor of a prime in the group order
occurs at least twice in the group order. The remaining primes occurring
once have only the specified element orders and centralizers. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ q : ℕ, q.Prime → q ∣ Nat.card G → ∃ y : G, q - 1 ∣ orderOf y) →
    (∀ p q : ℕ, p.Prime → Odd p → q.Prime → q ∣ Nat.card G → p ∣ q - 1 →
      p ^ 2 ∣ Nat.card G) →
    (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ Nat.card G → ∀ y : G, p ∣ orderOf y →
      orderOf y = p ∨
        (p.Coprime 6 ∧ (orderOf y = 2*p ∨ orderOf y = 3*p) ∧
          Nat.card (Subgroup.centralizer ({y} : Set G)) = orderOf y ∧
          ∃ x : G, orderOf x = p ∧ Nat.card (Subgroup.centralizer ({x} : Set G)) = 6*p)) →
    Nonempty (G ≃* Equiv.Perm (Fin 3))

/-- Exclude the exceptional pair of primes with simultaneous centralizer
orders 2p, 3p and 6p. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ^ 2 ∣ Nat.card G →
      (2*p + 1).Prime → 2*p + 1 ∣ Nat.card G → 9 ∣ Nat.card G →
      (∃ y : G, orderOf y = 2*p ∧ Nat.card (Subgroup.centralizer ({y} : Set G)) = 2*p) →
      (∃ w : G, orderOf w = 3*p ∧ Nat.card (Subgroup.centralizer ({w} : Set G)) = 3*p) →
      (∃ x : G, orderOf x = p ∧ Nat.card (Subgroup.centralizer ({x} : Set G)) = 6*p) →
      False

theorem main : H1 → H2 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H2 := by
  intro regular exceptional
  have solve (n : ℕ) : ∀ (K : Type) [Group K] [Fintype K] [Nontrivial K],
      Nat.card K = n → HasDistinctConjClassSizes K → Nonempty (K ≃* Equiv.Perm (Fin 3)) := by
    induction n using Nat.strong_induction_on with
    | h n ind =>
      intro K _ _ _ hK h
      have ih : ∀ (L : Type) [Group L] [Fintype L] [Nontrivial L],
          Nat.card L < Nat.card K → HasDistinctConjClassSizes L →
          Nonempty (L ≃* Equiv.Perm (Fin 3)) := by
        intro L _ _ _ lt hl
        exact ind (Nat.card L) (lt.trans_eq hK) L rfl hl
      apply regular K h (fun _ hq hd => lift_units h hq hd)
      · intro p q hp ho hq hd hdp
        by_contra hs
        obtain ⟨rfl, big, h9, hy, hw, hx⟩ := predecessor h ih hp ho hs hq hd hdp
        exact exceptional K h p hp big hs hq hd h9 hy hw hx
      · exact fun _ hp hs => spectrum h ih hp hs
  intro K _ _ _ h _ _ _ _ _ _ _
  exact solve (Nat.card K) K rfl h

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1_H2_R2
