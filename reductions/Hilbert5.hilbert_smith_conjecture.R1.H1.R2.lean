import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_R1
import Mathlib

/-!
# Extracting a prime component from a compact group

Inside a small compact abelian subgroup, the identity component is the only
case requiring a further structural hypothesis. When that component is
trivial, choose a prime detected by a finite quotient. Compactness gives a
single nonidentity element divisible by every integer prime to that prime.
Its image in every finite quotient has prime power order. Closing the graph
of its integer powers then constructs a continuous map on the adic integers.
A kernel argument handles both cases without assuming injectivity.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R2

open Set Filter Topology

/-- The no small subgroups criterion. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
    (∃ U ∈ 𝓝 (1 : G), ∀ K : Subgroup G, (K : Set G) ⊆ U → K = ⊥) →
      AdmitsLieGroupStructure G

/-- Only connected compact abelian groups without torsion remain here.
A single nonzero homomorphism suffices. -/
def H2 : Prop :=
  ∀ (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [ConnectedSpace A] [Nontrivial A],
    (∀ x : A, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (f : ℤ_[p] → A),
        (∀ a b, f (a + b) = f a * f b) ∧ Continuous f ∧ f 1 ≠ 1

variable {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [T2Space A]

/-- A clopen set about the identity contains its open translation stabilizer. -/
private lemma separate (hc : ∀ a ∈ connectedComponent (1 : A), a = 1)
    (x : A) (hx : x ≠ 1) : ∃ U : OpenSubgroup A, x ∉ U := by
  have h : x ∉ connectedComponent (1 : A) := fun h => hx (hc x h)
  rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at h
  obtain ⟨⟨S, hS, h1⟩, hxS⟩ := not_forall.mp h
  let H : Subgroup A :=
    { carrier := {g | ∀ y, g * y ∈ S ↔ y ∈ S}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb y
        rw [mul_assoc, ha, hb]
      inv_mem' := by
        intro a ha y
        simpa using (ha (a⁻¹ * y)).symm }
  obtain ⟨U, V, hU, _, hU1, hVS, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : A))) hS.1.isCompact
    (hS.2.preimage (continuous_fst.mul continuous_snd))
    (by rintro ⟨a,b⟩ ⟨ha,hb⟩; change a = 1 at ha; simpa [ha] using hb)
  have ho : IsOpen (H : Set A) := by
    apply H.isOpen_of_mem_nhds (g := 1)
    have hu : U ∈ 𝓝 (1 : A) := hU.mem_nhds (hU1 rfl)
    filter_upwards [hu, continuousAt_inv (show U ∈ 𝓝 (1 : A)⁻¹ by simpa using hu)] with g hg hi
    intro y
    constructor
    · intro hy
      have hy' : g⁻¹ * (g * y) ∈ S := huv (a := (g⁻¹, g * y)) ⟨hi, hVS hy⟩
      simpa using hy'
    · exact fun hy => huv (a := (g, y)) ⟨hg, hVS hy⟩
  refine ⟨⟨H, ho⟩, fun hm => hxS ?_⟩
  change x ∈ H at hm
  simpa using (hm 1).mpr h1

omit [T2Space A] in
/-- Keep a nonzero residue in one finite quotient while imposing all
prime-to-p divisibilities by compactness. -/
private lemma primePart (x : A) (U : OpenSubgroup A) (hx : x ∉ U) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (y : A), y ≠ 1 ∧
      ∀ V : OpenSubgroup A, ∃ k : ℕ, y ^ (p ^ k) ∈ V := by
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : q x ≠ 1 := fun he => hx ((QuotientGroup.eq_one_iff x).mp he)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hq)
  let I := {n : ℕ // ¬ p ∣ n}
  let T (n : I) := closure (range fun a : A => a ^ n.val)
  have hfinite : ∀ s : Finset I, ((U : Set A)ᶜ ∩ ⋂ n ∈ s, T n).Nonempty := by
    intro s
    let m := ∏ n ∈ s, n.val
    have hm : ¬p ∣ m := by
      intro he
      obtain ⟨i, _, hi⟩ := ((hp.prime.dvd_finsetProd_iff _).mp he)
      exact i.property hi
    refine ⟨x ^ m, ?_, mem_iInter₂.mpr fun n hn => subset_closure ?_⟩
    · intro hmem
      apply hm
      apply hd.trans
      rw [orderOf_dvd_iff_pow_eq_one, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hmem
    · obtain ⟨k, hk⟩ : n.val ∣ m := Finset.dvd_prod_of_mem _ hn
      exact ⟨x ^ k, by rw [hk, mul_comm, pow_mul]⟩
  obtain ⟨y, hy, hT⟩ := U.isOpen.isClosed_compl.isCompact.inter_iInter_nonempty
    T (fun _ => isClosed_closure) hfinite
  refine ⟨p, ⟨hp⟩, y, fun e => hy (e.symm ▸ U.one_mem), fun V => ?_⟩
  let N := Nat.card (A ⧸ V.toSubgroup)
  obtain ⟨k, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show N ≠ 0 from Nat.card_pos.ne') p hp.ne_one
  refine ⟨k, ?_⟩
  have hsub : T ⟨n, hn⟩ ⊆ {a : A | a ^ (p ^ k) ∈ V} := by
    apply closure_minimal _ (V.isClosed.preimage (continuous_id.pow _))
    rintro _ ⟨a, rfl⟩
    change (a ^ n) ^ (p ^ k) ∈ V
    rw [← pow_mul, mul_comm, ← he]
    exact V.toSubgroup.pow_index_mem a
  exact hsub (mem_iInter.mp hT _)

variable {p : ℕ} [Fact p.Prime]

/-- The closed graph of the integer powers projects bijectively onto
the adic integers. Open subgroups separate different second coordinates. -/
private lemma extendPowers (hc : ∀ a ∈ connectedComponent (1 : A), a = 1)
    (y : A) (hy : y ≠ 1) (hp : ∀ V : OpenSubgroup A, ∃ k : ℕ, y ^ (p ^ k) ∈ V) :
    ∃ f : ℤ_[p] → A, (∀ a b, f (a + b) = f a * f b) ∧ Continuous f ∧ f 1 ≠ 1 := by
  let S : Set (ℤ_[p] × A) := range fun n : ℤ => ((n : ℤ_[p]), y ^ n)
  have total : ∀ z : ℤ_[p], ∃ a : A, (z, a) ∈ closure S := by
    intro z
    have hz : z ∈ Prod.fst '' closure S := by
      apply closure_minimal _ (isClosedMap_fst_of_compactSpace _ isClosed_closure)
        (PadicInt.denseRange_intCast z)
      rintro _ ⟨n, rfl⟩
      exact ⟨(_, y ^ n), subset_closure ⟨n, rfl⟩, rfl⟩
    obtain ⟨⟨w,a⟩, ha, rfl⟩ := hz
    exact ⟨a, ha⟩
  have kernel : ∀ a : A, ((0 : ℤ_[p]), a) ∈ closure S → a = 1 := by
    intro a ha
    by_contra h
    obtain ⟨V, hv⟩ := separate hc a h
    obtain ⟨k, hk⟩ := hp V
    let r := (p : ℝ) ^ (-(k : ℤ))
    have hr : 0 < r := by
      have hp0 := (Fact.out : p.Prime).pos
      unfold r
      positivity
    obtain ⟨_, ⟨hn, hnv⟩, n, rfl⟩ := mem_closure_iff.mp ha _
      (Metric.isOpen_ball.prod V.isClosed.isOpen_compl)
      ⟨Metric.mem_ball_self hr, hv⟩
    change (n : ℤ_[p]) ∈ Metric.ball 0 r at hn
    rw [Metric.mem_ball, dist_zero_right] at hn
    obtain ⟨m, hm⟩ := PadicInt.norm_int_le_pow_iff_dvd.mp hn.le
    apply hnv
    change y ^ n ∈ V
    rw [hm, zpow_mul, ← Nat.cast_pow, zpow_natCast]
    exact V.zpow_mem hk m
  have sub : ∀ z w : ℤ_[p], ∀ a b : A, (z,a) ∈ closure S → (w,b) ∈ closure S →
      (z - w, a / b) ∈ closure S := by
    intro z w a b ha hb
    let d (t : (ℤ_[p] × A) × (ℤ_[p] × A)) :=
      (t.1.1 - t.2.1, t.1.2 / t.2.2)
    have hd : Continuous d := by unfold d; fun_prop
    have hpair : ((z,a), (w,b)) ∈ closure (S ×ˢ S) := by
      rw [closure_prod_eq]
      exact ⟨ha,hb⟩
    apply map_mem_closure hd hpair
    rintro ⟨_,_⟩ ⟨⟨m,rfl⟩, ⟨n,rfl⟩⟩
    exact ⟨m - n, by simp [d, zpow_sub, div_eq_mul_inv]⟩
  choose f hf using total
  have unique (z : ℤ_[p]) (a : A) (ha : (z,a) ∈ closure S) : f z = a := by
    apply div_eq_one.mp
    apply kernel
    simpa using sub z z _ _ (hf z) ha
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b
    apply (div_eq_iff_eq_mul).mp
    exact (unique a _ (by simpa using sub (a + b) b _ _ (hf _) (hf _))).symm
  · rw [continuous_iff_isClosed]
    intro T hT
    have he : f ⁻¹' T = Prod.fst '' (closure S ∩ Prod.snd ⁻¹' T) := by
      ext z
      constructor
      · exact fun h => ⟨(z, f z), ⟨hf z, h⟩, rfl⟩
      · rintro ⟨⟨z, a⟩, ⟨ha, ht⟩, rfl⟩
        change f z ∈ T
        rwa [unique z a ha]
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_closure.inter (hT.preimage continuous_snd))
  · rw [unique 1 y (subset_closure ⟨1, by simp⟩)]
    exact hy

omit [CompactSpace A] [IsTopologicalGroup A] in
/-- A closed additive kernel containing a nonzero element contains a
power of the prime, since it contains all integral multiples of that element. -/
private lemma faithful (ht : ∀ x : A, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (f : ℤ_[p] → A) (hf : ∀ a b, f (a + b) = f a * f b)
    (hcont : Continuous f) (h1 : f 1 ≠ 1) : Function.Injective f := by
  have h0 : f 0 = 1 := by simpa using (hf 0 0).symm
  have hmul (n : ℕ) (x : ℤ_[p]) : f (n * x) = f x ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hf, ih, pow_succ]
  intro a b hab
  have hker : f (a - b) = 1 := by
    apply mul_right_cancel (b := f b)
    rw [← hf, sub_add_cancel, one_mul, hab]
  by_contra hne
  have h := sub_ne_zero.mpr hne
  have hall (z : ℤ_[p]) : f (z * (a - b)) = 1 := by
    refine PadicInt.denseRange_natCast.induction_on
      (p := fun t : ℤ_[p] => f (t * (a - b)) = 1) z
      (isClosed_eq (hcont.comp (continuous_id.mul continuous_const)) continuous_const) ?_
    intro n
    rw [hmul, hker, one_pow]
  let u := PadicInt.unitCoeff h
  have he : (↑(u⁻¹) : ℤ_[p]) * (a - b) = (p : ℤ_[p]) ^ (a - b).valuation := by
    calc
      _ = (↑(u⁻¹) : ℤ_[p]) * (↑u * (p : ℤ_[p]) ^ (a - b).valuation) :=
        congrArg (fun t : ℤ_[p] => (↑(u⁻¹) : ℤ_[p]) * t) (PadicInt.unitCoeff_spec h)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hp0 := (Fact.out : p.Prime).pos
  apply h1
  apply ht _ (p ^ (a - b).valuation) (pow_pos hp0 _)
  rw [← hmul, mul_one, Nat.cast_pow, ← he]
  exact hall _

private lemma compactCase (hconn : H2) (x : A) (hx : x ≠ 1)
    (ht : ∀ a : A, ∀ n : ℕ, 0 < n → a ^ n = 1 → a = 1) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (f : ℤ_[q] → A),
      (∀ a b, f (a + b) = f a * f b) ∧ Continuous f ∧ Function.Injective f := by
  by_cases hc : ∀ a ∈ connectedComponent (1 : A), a = 1
  · obtain ⟨U, hu⟩ := separate hc x hx
    obtain ⟨q, hq, y, hy, hp⟩ := primePart x U hu
    obtain ⟨f, hf, hcont, h1⟩ := extendPowers hc y hy hp
    exact ⟨q, hq, f, hf, hcont, faithful ht f hf hcont h1⟩
  push Not at hc
  obtain ⟨a, ha, hne⟩ := hc
  let C := Subgroup.connectedComponentOfOne A
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponent (x := (1 : A)))
  have : CompactSpace C := isCompact_iff_compactSpace.mp
    (isClosed_connectedComponent (x := (1 : A))).isCompact
  have : Nontrivial C := ⟨⟨⟨a, ha⟩, 1, fun e => hne (congrArg Subtype.val e)⟩⟩
  have htC : ∀ z : C, ∀ n : ℕ, 0 < n → z ^ n = 1 → z = 1 := by
    intro z n hn he
    exact Subtype.ext (ht z n hn (by simpa using congrArg C.subtype he))
  obtain ⟨q, hq, f, hf, hcont, h1⟩ := hconn C htC
  exact ⟨q, hq, fun t => (f t : A), fun u v => by simp [hf],
    continuous_subtype_val.comp hcont, Subtype.val_injective.comp (faithful htC f hf hcont h1)⟩

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_R1.H1 := by
  intro hnss hconn G _ _ _ _ _ hG
  by_cases hsmall : ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
      ∃ F : Subgroup G, F ≠ ⊥ ∧ Finite F ∧ (F : Set G) ⊆ V
  · exact Or.inl hsmall
  right
  push Not at hsmall
  obtain ⟨V, hV, h1, hfree⟩ := hsmall
  obtain ⟨D, hd, hdv, hdc⟩ := local_compact_nhds (hV.mem_nhds h1)
  have hex : ∃ K : Subgroup G, (K : Set G) ⊆ D ∧ K ≠ ⊥ := by
    by_contra h
    push Not at h
    exact hG (hnss G ⟨D, hd, h⟩)
  obtain ⟨K, hk, hne⟩ := hex
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  let L := Subgroup.zpowers (g : G)
  let M := L.topologicalClosure
  have hMD : (M : Set G) ⊆ D := by
    rw [show M = L.topologicalClosure from rfl, Subgroup.topologicalClosure_coe]
    exact closure_minimal (fun _ h => hk ((Subgroup.zpowers_le.mpr g.property) h)) hdc.isClosed
  have hMV := hMD.trans hdv
  have hcomm : ∀ x y : L, x * y = y * x := by
    intro x y
    apply Subtype.ext
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp x.property
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp y.property
    change (x : G) * (y : G) = (y : G) * (x : G)
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  let : CommGroup M := L.commGroupTopologicalClosure hcomm
  have : CompactSpace M := isCompact_iff_compactSpace.mp
    (hdc.of_isClosed_subset L.isClosed_topologicalClosure hMD)
  let x : M := ⟨g, L.le_topologicalClosure (Subgroup.mem_zpowers _)⟩
  have hx : x ≠ 1 := fun e => hg (Subtype.ext (congrArg M.subtype e))
  have ht : ∀ a : M, ∀ n : ℕ, 0 < n → a ^ n = 1 → a = 1 := by
    intro a n hn ha
    by_contra hne'
    let F := Subgroup.zpowers (a : G)
    have hF : F ≠ ⊥ := by
      intro hb
      have hm : (a : G) ∈ F := Subgroup.mem_zpowers _
      rw [hb, Subgroup.mem_bot] at hm
      exact hne' (Subtype.ext hm)
    have hfin : Finite F := (finite_zpowers.mpr
      (show IsOfFinOrder (a : G) from isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n, hn, by simpa using congrArg M.subtype ha⟩)).to_subtype
    exact hfree F hF hfin (fun _ h => hMV ((Subgroup.zpowers_le.mpr a.property) h))
  obtain ⟨q, hq, f, hf, hcont, hinj⟩ := compactCase hconn x hx ht
  exact ⟨q, hq, fun t => (f t : G), fun a b => by simp [hf],
    continuous_subtype_val.comp hcont, Subtype.val_injective.comp hinj⟩

end OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H1_R2
