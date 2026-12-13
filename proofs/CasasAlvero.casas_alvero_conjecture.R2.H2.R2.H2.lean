import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R2
import Mathlib

/-!
# Casas-Alvero: transfer of a characteristic-zero counterexample to characteristic `p`
(`CasasAlvero.casas_alvero_conjecture.R2.H2.R2.H2`)

`H2` asks: if a monic `P` of positive degree over an algebraically closed field of
characteristic zero has the root form of the Casas-Alvero property but is not a power of a single
linear factor, then for every prime `p` there is a field of characteristic `p` carrying a monic
polynomial of the same degree with roots `0` and `1` and the same property.

This is the first half of the argument of Graf von Bothmer, Labs, Schicho and van de Woestijne,
taken from the merged proof `CasasAlvero.casas_alvero.prime_power`, without its degree
assumption:
* `P` splits; pick a root `a` and a root different from `a`.
* Localise the image of `ℤ` at `(p)` and extend it to a valuation subring `V` of the field; its
  residue field has characteristic `p`.
* Among the nonzero differences `r - a` of roots choose `c` of maximal valuation, so every
  `(r - a) / c` lies in `V`; the monic polynomial `QV` with these roots satisfies
  `C (c ^ n) * QV = P.comp (C c * X + C a)`, has roots `0` and `1`, and inherits the Casas-Alvero
  property through Taylor expansion of the Hasse derivatives.
* Reducing `QV` modulo the maximal ideal of `V` gives the required polynomial.
-/

open Polynomial CasasAlvero in
theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R2.H2 := by
  classical
  intro L _ _ _ P hPm hpos hPca hnot p hp
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsp.natDegree_eq_card_roots.symm
  have hprod : P = (P.roots.map fun r => X - C r).prod := by
    simpa [Multiset.map_id'] using hsp.eq_prod_roots_of_monic hPm
  obtain ⟨a, har⟩ := Multiset.exists_mem_of_ne_zero (s := P.roots) fun h0 => by
    rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨b₁, hb₁r, hb₁ne⟩ : ∃ b ∈ P.roots, b ≠ a := by
    by_contra! hall; refine hnot ⟨a, ?_⟩
    have hrep : P.roots = Multiset.replicate P.natDegree a := hcard ▸ Multiset.eq_replicate_card.mpr hall
    conv_lhs => rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate]
  let f : ℤ →+* L := Int.castRingHom L
  let A : Subring L := f.range
  let e : ℤ ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let Pi : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hPi : Pi.IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
  let P_A : Ideal A := Pi.map e.toRingHom
  have hPA : P_A.IsPrime := Ideal.map_isPrime_of_equiv e
  let R : LocalSubring L := LocalSubring.ofPrime A P_A
  obtain ⟨V, hRV⟩ := R.exists_le_valuationSubring
  have hpA : ((p : ℕ) : A) ∈ P_A := by
    rw [show ((p : ℕ) : A) = e (p : ℤ) by ext; simp [e, f]]
    exact Ideal.mem_map_of_mem e.toRingHom (Ideal.subset_span rfl)
  have hpR : ¬ IsUnit ((p : ℕ) : R.toSubring) :=
    (IsLocalRing.mem_maximalIdeal _).mp <| by
      rw [← map_natCast (algebraMap A R.toSubring), ← IsLocalization.AtPrime.map_eq_maximalIdeal P_A]
      exact Ideal.mem_map_of_mem _ hpA
  have hpV : ((p : ℕ) : V) ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal _).mpr fun hu => hpR (hRV.2.1 _ (by rwa [map_natCast]))
  have hchar : CharP (IsLocalRing.ResidueField V) p :=
    ringChar.of_eq <| (hp.eq_one_or_self_of_dvd _ (ringChar.dvd <| by
      rw [← map_natCast (IsLocalRing.residue V)]; exact (IsLocalRing.residue_eq_zero_iff _).mpr hpV)).resolve_left
      CharP.ringChar_ne_one
  let s : Finset L := (P.roots.toFinset.image (· - a)).erase 0
  have hsne : s.Nonempty := ⟨b₁ - a, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hb₁ne,
    Finset.mem_image.mpr ⟨b₁, Multiset.mem_toFinset.mpr hb₁r, rfl⟩⟩⟩
  obtain ⟨c, hcs, hcmax⟩ := s.exists_max_image V.valuation hsne
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp hcs).1
  obtain ⟨b₀, hb₀f, hb₀e⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hcs).2
  have hrmV (r : L) (hr : r ∈ P.roots) : (r - a) / c ∈ V := by
    by_cases hra : r = a
    · subst hra; simp [V.zero_mem]
    · obtain ⟨u, hu⟩ := (V.valuation_le_iff _ _).mp (hcmax _ (Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr hra, Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩⟩))
      rw [← hu, mul_div_cancel_right₀ _ hc0]; exact u.2
  let rV : Multiset V := P.roots.attach.map fun r => ⟨(r.1 - a) / c, hrmV r.1 r.2⟩
  let QV : V[X] := (rV.map fun x => X - C x).prod
  have hQVm : QV.Monic := monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hQVd : QV.natDegree = P.natDegree := by
    simpa [QV, rV] using (natDegree_multiset_prod_X_sub_C_eq_card rV).trans
      (by simpa [rV] using hcard)
  have hQVr (x : V) (hx : x ∈ rV) : QV.IsRoot x := by
    rw [IsRoot, eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C x, Multiset.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩)
  have hQV0 : QV.IsRoot 0 := hQVr 0 (Multiset.mem_map.mpr ⟨⟨a, har⟩, Multiset.mem_attach _ _, by ext; simp⟩)
  have hQV1 : QV.IsRoot 1 := hQVr 1 (Multiset.mem_map.mpr
    ⟨⟨b₀, Multiset.mem_toFinset.mp hb₀f⟩, Multiset.mem_attach _ _, by ext; simp [hb₀e, div_self hc0]⟩)
  have hQLeq : C (c ^ P.natDegree) * QV.map V.subtype = P.comp (C c * X + C a) := by
    have hmap : QV.map V.subtype = (P.roots.map fun r => X - C ((r - a) / c)).prod := by
      simp only [QV, rV, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.map_sub, map_X, map_C]
      congr 1; conv_rhs => rw [← Multiset.attach_map_val P.roots]
      rw [Multiset.map_map]; simp
    rw [hmap]; conv_rhs => rw [hprod]
    rw [multiset_prod_comp]
    have ht (r : L) : (X - C r).comp (C c * X + C a) = C c * (X - C ((r - a) / c)) := by
      simp only [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hc0, map_sub]; ring
    simp only [Multiset.map_map, Function.comp_def, ht]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow, hcard]
  let π := IsLocalRing.residue V
  let Q := QV.map π
  have hQm : Q.Monic := hQVm.map π
  have hQd : Q.natDegree = P.natDegree := by rw [hQVm.natDegree_map π, hQVd]
  have hQ0 : Q.IsRoot 0 := by simpa only [map_zero] using hQV0.map (f := π)
  have hQ1 : Q.IsRoot 1 := by simpa only [map_one] using hQV1.map (f := π)
  have hQca : HasCasasAlveroPropᵣ Q := fun i hi => by
    rw [hQVm.natDegree_map π, hQVd] at hi
    obtain ⟨r, hrP, hrd⟩ := hPca i hi
    have hrr : r ∈ P.roots := (mem_roots hPm.ne_zero).mpr hrP
    let x : V := ⟨(r - a) / c, hrmV r hrr⟩
    have hdm : (hasseDeriv i (QV.map V.subtype)).eval (x : L) = 0 := by
      have h1 := congrArg (fun g => (hasseDeriv i g).eval (x : L)) hQLeq
      have hev : (hasseDeriv i (P.comp (C c * X + C a))).eval (x : L) =
          c ^ i * (hasseDeriv i P).eval (c * (x : L) + a) := by
        have hlin : (C c * X + C a).comp (X + C (x : L)) = (X + C (c * (x : L) + a)).comp (C c * X) := by
          simp [add_comp, mul_comp, C_comp, X_comp, mul_add, add_assoc]
        rw [← taylor_coeff, taylor_apply, comp_assoc, hlin, ← comp_assoc,
          ← taylor_apply (c * (x : L) + a) P, Polynomial.comp_C_mul_X_coeff, mul_comm, taylor_coeff]
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, eval_mul, eval_C, hev, show c * (x : L) + a = r by dsimp [x]; rw [mul_div_cancel₀ _ hc0, sub_add_cancel],
        IsRoot.def.mp hrd, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hc0)
    have hxi : (QV.hasseDeriv i).IsRoot x := by
      rw [IsRoot.def]; apply V.subtype_injective; rw [map_zero, ← eval_map_apply, ← hasseDeriv_map]; exact hdm
    exact ⟨π x,
      (hQVr x (Multiset.mem_map.mpr ⟨⟨r, hrr⟩, Multiset.mem_attach _ _, rfl⟩)).map,
      by simpa only [Q, hasseDeriv_map] using hxi.map (f := π)⟩
  exact ⟨IsLocalRing.ResidueField V, inferInstance, hchar, Q, hQm, hQd, hQ0, hQ1, hQca⟩
