import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R1

/-!
# Correcting a relator modulo the derived subgroup of an exponent kernel

Erasure of the first generator sends the tail to the remaining basis.
Subtracting the tail exponents gives an integral character killing the tail.
Normal generation forces the first relator to have character one up to sign.

In the quotient by the derived subgroup of the character kernel, products of
conjugates of the first generator have a useful normal form. Their discrepancy
from a power is a single commutator with that generator. One conjugation
therefore puts the entire error into the derived subgroup of the kernel.
After imposing the tail it lies in the second derived subgroup, settling the
case of a metabelian tail quotient.

The first remaining question asks to remove all finite detections of this
error simultaneously. The second treats a nontrivial error invisible to
every finite quotient of the group presented by the tail.
-/

open AndrewsCurtis Function Relation Subgroup
open scoped commutatorElement

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1_H2_R1

section Correction

variable {G : Type} [Group G] (χ : G →* Multiplicative ℤ) (x : G)

/-- The defect of a conjugate, computed in the quotient with abelian kernel. -/
private theorem collect (hx : (χ x).toAdd = 1) (w : G) (hw : w ∈ normalClosure {x}) :
    let q := QuotientGroup.mk' ⁅χ.ker, χ.ker⁆
    ∃ u ∈ χ.ker, q w = ⁅q u, q x⁆ * q x ^ (χ w).toAdd := by
  let q := QuotientGroup.mk' ⁅χ.ker, χ.ker⁆
  let D (u : G) := ⁅q u, q x⁆
  have ab (a b : G) (ha : a ∈ χ.ker) (hb : b ∈ χ.ker) : Commute (q a) (q b) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator ha hb)
  have product (u v : G) (hu : u ∈ χ.ker) (hv : v ∈ χ.ker) :
      D (u * v) = D u * D v := by
    have hc := ab u ⁅v,x⁆ hu (by
      simp [MonoidHom.mem_ker, commutatorElement_def, MonoidHom.mem_ker.mp hv])
    rw [map_commutatorElement] at hc
    change Commute (q u) (D v) at hc
    calc
      D (u * v) = q u * D v * (q u)⁻¹ * D u := by
        simp only [D, commutatorElement_def, map_mul]
        group
      _ = D v * D u := by rw [hc.eq, mul_inv_cancel_right]
      _ = D u * D v := by
        have e := ab ⁅v,x⁆ ⁅u,x⁆
          (by simp [MonoidHom.mem_ker, commutatorElement_def, MonoidHom.mem_ker.mp hv])
          (by simp [MonoidHom.mem_ker, commutatorElement_def, MonoidHom.mem_ker.mp hu])
        rw [map_commutatorElement, map_commutatorElement] at e
        exact e.eq
  have shift (v : G) (k : ℤ) :
      D (x ^ k * v * (x ^ k)⁻¹) = q x ^ k * D v * (q x ^ k)⁻¹ := by
    simp only [D, commutatorElement_def, map_mul, map_inv, map_zpow]
    group
  change ∃ u ∈ χ.ker, q w = D u * q x ^ (χ w).toAdd
  induction hw using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b, hb, he⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain rfl : b = x := hb
    obtain ⟨g, rfl⟩ := isConj_iff.mp he
    refine ⟨g * b ^ (-(χ g).toAdd), ?_, ?_⟩
    · apply MonoidHom.mem_ker.mpr
      apply Multiplicative.toAdd.injective
      simp [hx]
    · have e : (χ (g * b * g⁻¹)).toAdd = 1 := by simp [hx]
      rw [e, zpow_one]
      simp only [D, commutatorElement_def, map_mul, map_inv, map_zpow]
      group
  | one => exact ⟨1, χ.ker.one_mem, by simp [D]⟩
  | mul a b _ _ ia ib =>
    obtain ⟨u, hu, eu⟩ := ia
    obtain ⟨v, hv, ev⟩ := ib
    let k := (χ a).toAdd
    have h : x ^ k * v * (x ^ k)⁻¹ ∈ χ.ker := (inferInstance : χ.ker.Normal).conj_mem _ hv _
    refine ⟨_, χ.ker.mul_mem hu h, ?_⟩
    rw [map_mul, eu, ev, product _ _ hu h, shift, map_mul, toAdd_mul, zpow_add]
    dsimp [k]
    group
  | inv a _ ia =>
    obtain ⟨u, hu, eu⟩ := ia
    have hi : D u⁻¹ = (D u)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← product _ _ (χ.ker.inv_mem hu) hu, inv_mul_cancel]
      simp [D]
    refine ⟨_, (inferInstance : χ.ker.Normal).conj_mem _ (χ.ker.inv_mem hu) (x ^ (-(χ a).toAdd)), ?_⟩
    rw [map_inv, eu, shift, hi, map_inv, toAdd_inv]
    group

/-- One conjugation moves any word of exponent one in the normal closure
of x to x modulo the derived subgroup of the kernel. -/
theorem correct (hx : (χ x).toAdd = 1) {w : G} (hw : w ∈ normalClosure {x})
    (he : (χ w).toAdd = 1) :
    ∃ u ∈ χ.ker, (u⁻¹ * w * u)⁻¹ * x ∈ ⁅χ.ker, χ.ker⁆ := by
  let q := QuotientGroup.mk' ⁅χ.ker, χ.ker⁆
  obtain ⟨u, hu, eq⟩ := collect χ x hx w hw
  refine ⟨u, hu, QuotientGroup.eq.mp ?_⟩
  change q (u⁻¹ * w * u) = q x
  change q w = ⁅q u, q x⁆ * q x ^ (χ w).toAdd at eq
  rw [map_mul, map_mul, map_inv, eq, he, zpow_one, commutatorElement_def]
  group

end Correction

variable {n : ℕ}

private theorem erased_mem {w : FreeGroup (Fin (n + 1))}
    (hw : FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) w = 1) :
    w ∈ normalClosure {FreeGroup.of (0 : Fin (n + 1))} := by
  let q := QuotientGroup.mk' (normalClosure {FreeGroup.of (0 : Fin (n + 1))})
  let t := FreeGroup.map (Fin.succ : Fin n → Fin (n + 1))
  have factor : (q.comp t).comp (FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))) = q := by
    apply FreeGroup.ext_hom
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : q (FreeGroup.of 0) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
      simp [h]
    · simp [t]
  apply (QuotientGroup.eq_one_iff _).mp
  change q w = 1
  rw [← factor, MonoidHom.comp_apply, hw, map_one]

private theorem character (r : RelatorTuple (n + 1)) (hr : NormallyGenerates r)
    (hp : ∀ i, FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (r i) =
      (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) i) :
    ∃ χ : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ, (χ (FreeGroup.of 0)).toAdd = 1 ∧
      (∀ j : Fin n, χ (r j.succ) = 1) ∧
      ((χ (r 0)).toAdd = 1 ∨ (χ (r 0)).toAdd = -1) := by
  let e : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ :=
    FreeGroup.lift (Fin.cons (Multiplicative.ofAdd 1) (fun _ => 1))
  let b := FreeGroup.lift (fun j : Fin n => e (r j.succ))
  let χ := e / b.comp (FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)))
  have hx : (χ (FreeGroup.of 0)).toAdd = 1 := by simp [χ, e]
  have ht (j : Fin n) : χ (r j.succ) = 1 := by
    simp only [χ, MonoidHom.div_apply, MonoidHom.comp_apply, hp, Fin.cons_succ]
    simp [b]
  refine ⟨χ, hx, ht, ?_⟩
  let Z := (zpowers (χ (r 0))).comap χ
  have hle : normalClosure (Set.range r) ≤ Z := by
    apply normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    change χ (r i) ∈ zpowers (χ (r 0))
    refine Fin.cases (mem_zpowers _) (fun j => ?_) i
    rw [ht]
    exact one_mem _
  have hm : χ (FreeGroup.of 0) ∈ zpowers (χ (r 0)) :=
    hle (by rw [hr]; exact mem_top _)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hm
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := k)
  rw [← Int.toAdd_zpow, hk, hx]

/-- The character kernel maps into the derived subgroup after imposing the tail. -/
private theorem represent (r : RelatorTuple (n + 1))
    (hp : ∀ j : Fin n, FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (r j.succ) = FreeGroup.of j)
    (χ : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ) (hx : (χ (FreeGroup.of 0)).toAdd = 1)
    (ht : ∀ j : Fin n, χ (r j.succ) = 1)
    (a : FreeGroup (Fin (n + 1))) (ha : a ∈ χ.ker) :
    ∃ t ∈ normalClosure (Set.range (fun j : Fin n => r j.succ)),
      a * t⁻¹ ∈ _root_.commutator (FreeGroup (Fin (n + 1))) := by
  let T := normalClosure (Set.range (fun j : Fin n => r j.succ))
  let p := FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))
  have hmap : p.comp (FreeGroup.lift (fun j : Fin n => r j.succ)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    simpa using hp j
  have hsurj : Surjective p := fun w => ⟨_, DFunLike.congr_fun hmap w⟩
  have hall : T.map p = ⊤ := by
    rw [show T = normalClosure (Set.range (fun j : Fin n => r j.succ)) from rfl,
      map_normalClosure _ _ hsurj, ← Set.range_comp']
    simp only [p, hp]
    exact top_unique (by
      rw [← FreeGroup.closure_range_of]
      exact Subgroup.closure_le _ |>.mpr subset_normalClosure)
  have hmem : p a ∈ T.map p := by rw [hall]; exact mem_top _
  obtain ⟨t, hT, he⟩ := hmem
  refine ⟨t, hT, ?_⟩
  have hker : T ≤ χ.ker := by
    apply normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact ht j
  have he' : p (a * t⁻¹) = 1 := by simp [he]
  obtain ⟨u, _, hu⟩ := collect χ (FreeGroup.of 0) hx _ (erased_mem he')
  have hzero : χ (a * t⁻¹) = 1 := χ.ker.mul_mem ha (χ.ker.inv_mem (hker hT))
  rw [hzero, toAdd_one, zpow_zero, mul_one, ← map_commutatorElement] at hu
  let C := _root_.commutator (FreeGroup (Fin (n + 1)))
  have hle : ⁅χ.ker, χ.ker⁆ ≤ C := commutator_mono le_top le_top
  have heq : (a * t⁻¹)⁻¹ * ⁅u, FreeGroup.of 0⁆ ∈ C := hle (QuotientGroup.eq.mp hu)
  have hc : ⁅u, FreeGroup.of (0 : Fin (n + 1))⁆ ∈ C :=
    commutator_mem_commutator (mem_top _) (mem_top _)
  exact C.inv_mem_iff.mp ((C.mul_mem_cancel_right hc).mp heq)

/-- Passing to the tail quotient turns the kernel correction into a
second derived correction. -/
private theorem second (r : RelatorTuple (n + 1))
    (hp : ∀ j : Fin n, FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (r j.succ) = FreeGroup.of j)
    (χ : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ) (hx : (χ (FreeGroup.of 0)).toAdd = 1)
    (ht : ∀ j : Fin n, χ (r j.succ) = 1) :
    let C := _root_.commutator (FreeGroup (Fin (n + 1)))
    ⁅χ.ker, χ.ker⁆ ≤ normalClosure (Set.range (fun j : Fin n => r j.succ)) ⊔ ⁅C, C⁆ := by
  let C := _root_.commutator (FreeGroup (Fin (n + 1)))
  let T := normalClosure (Set.range (fun j : Fin n => r j.succ))
  let N := T ⊔ ⁅C, C⁆
  let q := QuotientGroup.mk' N
  have adjust (a : FreeGroup (Fin (n + 1))) (ha : a ∈ χ.ker) : ∃ b ∈ C, q a = q b := by
    obtain ⟨t, ht', hb⟩ := represent r hp χ hx ht a ha
    have hq : q t = 1 := (QuotientGroup.eq_one_iff _).mpr ((le_sup_left : T ≤ N) ht')
    exact ⟨_, hb, by rw [map_mul, map_inv, hq, inv_one, mul_one]⟩
  apply commutator_le.mpr
  intro a ha b hb
  obtain ⟨a', ha', ea⟩ := adjust a ha
  obtain ⟨b', hb', eb⟩ := adjust b hb
  apply (QuotientGroup.eq_one_iff (N := N) _).mp
  change q ⁅a,b⁆ = 1
  rw [map_commutatorElement, ea, eb, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr ((le_sup_right : ⁅C, C⁆ ≤ N) (commutator_mem_commutator ha' hb'))

private theorem orient (r : RelatorTuple (n + 1)) (χ : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ)
    (he : (χ (r 0)).toAdd = 1 ∨ (χ (r 0)).toAdd = -1)
    (hp : FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (r 0) = 1) :
    ∃ s, Equivalent r s ∧ (∀ j : Fin n, s j.succ = r j.succ) ∧
      FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (s 0) = 1 ∧
      (χ (s 0)).toAdd = 1 ∧ (s 0 = r 0 ∨ s 0 = (r 0)⁻¹) := by
  rcases he with h | h
  · exact ⟨r, .refl _, fun _ => rfl, hp, h, Or.inl rfl⟩
  · exact ⟨_, .rel _ _ (Move.invert r 0), by simp, by simp [hp], by simp [h], Or.inr (update_self ..)⟩

/-- Only slot zero is changed. The erased tuple is preserved. -/
theorem normalize (r : RelatorTuple (n + 1)) (hr : NormallyGenerates r)
    (hp : ∀ i, FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (r i) =
      (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) i) :
    let C := _root_.commutator (FreeGroup (Fin (n + 1)))
    ∃ s, Equivalent r s ∧ NormallyGenerates s ∧
      (∀ j : Fin n, s j.succ = r j.succ) ∧
      FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (s 0) = 1 ∧
      (s 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => s j.succ)) ⊔ ⁅C, C⁆ := by
  obtain ⟨χ, hx, ht, he⟩ := character r hr hp
  obtain ⟨a, ha, hat, ha0, hχ, hor⟩ := orient r χ he (by simpa using hp 0)
  obtain ⟨u, _, hu⟩ := correct χ (FreeGroup.of 0) hx (erased_mem ha0) hχ
  let s := update a 0 (u⁻¹ * a 0 * (u⁻¹)⁻¹)
  have heq : Equivalent r s := .trans _ _ _ ha (.rel _ _ (Move.conjugate a 0 u⁻¹))
  have htail (j : Fin n) : s j.succ = r j.succ := by simp [s, hat]
  have hs : NormallyGenerates s := by
    let N := normalClosure (Set.range s)
    have hm (i) : s i ∈ N := subset_normalClosure ⟨i, rfl⟩
    have ha' : a 0 ∈ N := by
      simpa [s, mul_assoc] using (inferInstance : N.Normal).conj_mem _ (hm 0) u
    change N = ⊤
    apply top_unique
    rw [← hr]
    apply normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    change r i ∈ N
    refine Fin.cases ?_ (fun j => (htail j) ▸ hm j.succ) i
    rcases hor with h | h
    · rwa [← h]
    · rw [h] at ha'
      exact N.inv_mem_iff.mp ha'
  refine ⟨s, heq, hs, htail, by simp [s, ha0], ?_⟩
  have hsucc (j : Fin n) :
      FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (r j.succ) = FreeGroup.of j := by
    simpa using hp j.succ
  simp only [s, update_self, inv_inv, update_of_ne (Fin.succ_ne_zero _), hat]
  exact second r hsucc χ hx ht hu

/-- If the tail kills the second derived subgroup, the corrected relator
can be replaced by the first generator. Erasure then clears every other
slot, giving a path all the way to the standard basis. -/
theorem metabelian_case (r : RelatorTuple (n + 1)) (hr : NormallyGenerates r)
    (hp : ∀ i, FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) (r i) =
      (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)) i)
    (hm : let C := _root_.commutator (FreeGroup (Fin (n + 1)))
          ⁅C, C⁆ ≤ normalClosure (Set.range (fun j : Fin n => r j.succ))) :
    Equivalent r (standardRelators (n + 1)) := by
  obtain ⟨s, hrs, _, htail, _, hc⟩ := normalize r hr hp
  have he : normalClosure (Set.range (fun j : Fin n => s j.succ)) =
      normalClosure (Set.range (fun j : Fin n => r j.succ)) := by
    simp only [htail]
  have hle : normalClosure (Set.range (fun j : Fin n => s j.succ)) ≤ normalClosure (s '' {i | i ≠ 0}) := by
    apply normalClosure_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, Fin.succ_ne_zero _, rfl⟩
  rw [← he] at hm
  have hmem : (s 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => s j.succ)) :=
    (sup_le (le_refl (normalClosure (Set.range (fun j : Fin n => s j.succ)))) hm) hc
  let t := update s 0 (FreeGroup.of 0)
  have hst : Equivalent s t :=
    OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1.replace_mod_others s 0 _ (hle hmem)
  refine .trans _ _ _ hrs (.trans _ _ _ hst ?_)
  apply OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1.clear_kernel t
    (FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n)))
  · simp
  · intro j
    simp
  · exact update_self ..
  · intro j
    simpa [t, htail] using hp j.succ

/-- If a finite image separates the corrected words, find a single
representative that makes them agree in all finite images of its tail.
The representative must retain standard erasure and metabelian agreement. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : RelatorTuple (n + 1),
    let C := _root_.commutator (FreeGroup (Fin (n + 1)))
    let p := FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))
    let e := (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))
    NormallyGenerates r → (∀ i, p (r i) = e i) →
    (r 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => r j.succ)) ⊔ ⁅C, C⁆ →
    (∃ (G : Type) (_ : Group G) (_ : Finite G) (f : FreeGroup (Fin (n + 1)) →* G),
      (∀ j : Fin n, f (r j.succ) = 1) ∧ f (r 0) ≠ f (FreeGroup.of 0)) →
    ∃ s, Equivalent r s ∧ NormallyGenerates s ∧ (∀ i, p (s i) = e i) ∧
      (s 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => s j.succ)) ⊔ ⁅C, C⁆ ∧
      ∀ (G : Type) [Group G] [Finite G] (f : FreeGroup (Fin (n + 1)) →* G),
        (∀ j : Fin n, f (s j.succ) = 1) → f (s 0) = f (FreeGroup.of 0)

/-- Extract the first generator when the remaining nonidentity error
belongs to the finite residual of the tail presentation. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : RelatorTuple (n + 1),
    let C := _root_.commutator (FreeGroup (Fin (n + 1)))
    let p := FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))
    let e := (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))
    NormallyGenerates r → (∀ i, p (r i) = e i) →
    (r 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => r j.succ)) ⊔ ⁅C, C⁆ →
    (∀ (G : Type) [Group G] [Finite G] (f : FreeGroup (Fin (n + 1)) →* G),
      (∀ j : Fin n, f (r j.succ) = 1) → f (r 0) = f (FreeGroup.of 0)) →
    (r 0)⁻¹ * FreeGroup.of 0 ∉ normalClosure (Set.range (fun j : Fin n => r j.succ)) →
    ∃ s, Equivalent r s ∧ (s 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => s j.succ))

theorem main : H1 → H2 → OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1.H2 := by
  intro finiteStep residual n hn r hr hp
  obtain ⟨s, hrs, hs, htail, h0, hc⟩ := normalize r hr hp
  let p := FreeGroup.lift (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))
  let e := (Fin.cons 1 FreeGroup.of : Fin (n + 1) → FreeGroup (Fin n))
  let C := _root_.commutator (FreeGroup (Fin (n + 1)))
  have hps (i) : p (s i) = e i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [e, p] using h0
    · rw [htail]
      exact hp _
  have finish (t : RelatorTuple (n + 1)) (hst : Equivalent s t)
      (ht : NormallyGenerates t) (hpt : ∀ i, p (t i) = e i)
      (hct : (t 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => t j.succ)) ⊔ ⁅C, C⁆)
      (hfin : ∀ (G : Type) [Group G] [Finite G] (f : FreeGroup (Fin (n + 1)) →* G),
        (∀ j : Fin n, f (t j.succ) = 1) → f (t 0) = f (FreeGroup.of 0)) :
      ∃ u, Equivalent r u ∧ (u 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => u j.succ)) := by
    have hrt : Equivalent r t := .trans _ _ _ hrs hst
    by_cases hm : (t 0)⁻¹ * FreeGroup.of 0 ∈ normalClosure (Set.range (fun j : Fin n => t j.succ))
    · exact ⟨t, hrt, hm⟩
    obtain ⟨u, htu, hu⟩ := residual n hn t ht hpt hct hfin hm
    exact ⟨u, .trans _ _ _ hrt htu, hu⟩
  by_cases hd : ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : FreeGroup (Fin (n + 1)) →* G),
      (∀ j : Fin n, f (s j.succ) = 1) ∧ f (s 0) ≠ f (FreeGroup.of 0)
  · obtain ⟨t, hst, ht, hpt, hct, hfin⟩ := finiteStep n hn s hs hps hc hd
    exact finish t hst ht hpt hct hfin
  · apply finish s (.refl _) hs hps hc
    intro G _ _ f hf
    exact Classical.byContradiction fun h => hd ⟨G, inferInstance, inferInstance, f, hf, h⟩

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R1_H2_R1
