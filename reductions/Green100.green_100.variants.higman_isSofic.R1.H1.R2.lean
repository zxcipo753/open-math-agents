import OMAReductions.R_Green100_green_100_variants_higman_isSofic_R1

/-!
# Cyclic models for separating conjugates of generator powers

The first input concerns maps on a finite interval with cyclic addition.
The second is a uniform repair estimate for approximate fourth iterates.
After repair, a single translation and its three rotated conjugates give
the four generators. The size of the interval controls all the powers
on a prescribed finite test set. Normal closure induction bounds the loss
when replacing a word by a conjugate representative. The reindexing and
normal closure arguments adapt those in the parent reduction
Green100.green_100.variants.higman_isSofic.R1.
-/

open Green100

namespace OMA.R_Green100_green_100_variants_higman_isSofic_R1_H1_R2

/-- Approximate exponential recurrence and approximate fourth return.
No injectivity or surjectivity of the map is required. -/
def H1 : Prop :=
  ∀ (B : ℕ) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (_ : NeZero n), B < n ∧ ∃ F : Fin n → Fin n,
      (hammingDist (F^[4]) id : ℝ) ≤ ε * n ∧
      (hammingDist (fun x => F (x + 1)) (fun x => F x + F x) : ℝ) ≤ ε * n

/-- Repair an approximate fourth return while controlling the conjugation
error. The comparison map D need not be a permutation. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F D : Fin n → Fin n) (s : Equiv.Perm (Fin n)),
    ∃ f : Equiv.Perm (Fin n), f ^ 4 = 1 ∧
      hammingDist (⇑(f * s * f⁻¹)) D ≤
        hammingDist (fun x => F (s x)) (fun x => D (F x)) +
          2 * hammingDist (F^[4]) id

private abbrev W := FreeGroup (ZMod 4)
private abbrev P (n : ℕ) := Equiv.Perm (Fin n)
private def rel (i : ZMod 4) : W :=
  (FreeGroup.of (i+1))⁻¹ * FreeGroup.of i * FreeGroup.of (i+1) * (FreeGroup.of i ^ 2)⁻¹
private def q : W →* HigmanGroup := PresentedGroup.mk (Set.range rel)

variable {n : ℕ}

private theorem reindex (a b : Fin n → Fin n) (s : P n) :
    hammingDist (fun x => a (s x)) (fun x => b (s x)) = hammingDist a b := by
  unfold hammingDist
  refine Finset.card_bij (fun x _ => s x) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · exact fun _ _ _ _ h => s.injective h
  · intro y hy
    exact ⟨s.symm y, by simpa using hy, s.apply_symm_apply y⟩

private noncomputable def len (a : P n) := hammingDistNorm a 1

private theorem undo (a : P n) (x : Fin n) : a⁻¹ (a x) = x := a.symm_apply_apply x

private theorem inv_len (a : P n) : len a⁻¹ = len a := by
  have h := reindex (⇑a⁻¹) id a
  simp only [undo, id_eq] at h
  unfold len hammingDistNorm
  rw [hammingDist_comm] at h
  exact congrArg (fun k : ℕ => (k : ℝ) / n) h.symm

private theorem conj_len (a b : P n) : len (MulAut.conj a b) = len b := by
  have h := reindex (⇑(MulAut.conj a b)) id a
  simp only [MulAut.conj_apply, Equiv.Perm.mul_apply, undo, id_eq] at h
  have he : hammingDist (fun x => a (b x)) (fun x => a x) = hammingDist (⇑b) id :=
    hammingDist_comp (fun _ x => a x) (fun _ => a.injective)
  exact congrArg (fun k : ℕ => (k : ℝ) / n) (h.symm.trans he)

private theorem mul_len (a b : P n) : len (a*b) ≤ len a + len b := by
  unfold len hammingDistNorm
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have h := hammingDist_triangle (⇑(a*b)) (⇑b) (⇑(1 : P n))
  have h' : hammingDist (⇑(a*b)) (⇑b) = hammingDist (⇑a) (⇑(1 : P n)) :=
    reindex (⇑a) id b
  rw [h'] at h
  exact_mod_cast h

private theorem kernel_bound (w : W) (hw : q w = 1) :
    ∃ C : ℕ, ∀ (m : ℕ) (φ : W →* P m) (δ : ℝ),
      (∀ i, len (φ (rel i)) ≤ δ) → len (φ w) ≤ C * δ := by
  have hm : w ∈ Subgroup.normalClosure (Set.range rel) := PresentedGroup.mk_eq_one_iff.mp hw
  clear hw
  induction hm using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨a, rfl⟩ := isConj_iff.mp h
    refine ⟨1, fun m φ δ hφ => ?_⟩
    rw [map_mul, map_mul, map_inv, ← MulAut.conj_apply, conj_len, Nat.cast_one, one_mul]
    exact hφ i
  | one => exact ⟨0, fun _ _ _ _ => by simp [len, hammingDistNorm]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u+v, fun m φ δ hφ => ?_⟩
    rw [map_mul, Nat.cast_add, add_mul]
    exact (mul_len _ _).trans (add_le_add (hu m φ δ hφ) (hv m φ δ hφ))
  | inv x _ hx =>
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, fun m φ δ hφ => by rw [map_inv, inv_len]; exact hu m φ δ hφ⟩

private def rot (f s : P n) (i : ZMod 4) : P n :=
  MulAut.conj (f ^ i.val) s⁻¹

private theorem next_rot (f s : P n) (hf : f^4 = 1) (i : ZMod 4) :
    rot f s (i+1) = MulAut.conj (f ^ i.val) (MulAut.conj f s⁻¹) := by
  have h : f ^ (i+1).val = f ^ i.val * f := by
    fin_cases i <;> try rfl
    change f^0 = f^3 * f
    rw [pow_zero, ← pow_succ]
    exact hf.symm
  unfold rot
  rw [h, map_mul]
  rfl

private theorem diff_len (a b : P n) : len (a*b⁻¹) = hammingDistNorm a b := by
  have h := reindex (⇑(a*b⁻¹)) id b
  simp only [Equiv.Perm.mul_apply, undo, id_eq] at h
  exact congrArg (fun k : ℕ => (k : ℝ) / n) h.symm

private theorem base_len (s b : P n) :
    len (b * s⁻¹ * b⁻¹ * (s⁻¹ ^ 2)⁻¹) = hammingDistNorm (s^2*b) (b*s) := by
  rw [← diff_len, ← conj_len (s^2) (b * s⁻¹ * b⁻¹ * (s⁻¹ ^ 2)⁻¹), MulAut.conj_apply]
  congr 1
  group

private theorem rel_len (f s : P n) (hf : f^4 = 1) (i : ZMod 4) :
    len (FreeGroup.lift (rot f s) (rel i)) =
      hammingDistNorm (s^2 * (f*s*f⁻¹)) ((f*s*f⁻¹)*s) := by
  simp only [rel, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, next_rot f s hf i]
  have h := conj_len (f ^ i.val)
    (MulAut.conj f s * s⁻¹ * (MulAut.conj f s)⁻¹ * (s⁻¹ ^ 2)⁻¹)
  rw [base_len] at h
  simp only [map_mul, map_inv, map_pow] at h
  rw [← MulAut.conj_apply f s]
  simpa only [rot, map_inv, inv_inv, map_pow] using h

set_option maxHeartbeats 600000 in
private theorem twice_error [NeZero n] (b : P n) :
    let s : P n := Equiv.addRight 1
    let D := fun x : Fin n => x + x
    hammingDist (⇑(s^2*b)) (⇑(b*s)) ≤ 2 * hammingDist (⇑b) D := by
  intro s D
  have eq : (fun x => (s^2) (D x)) = (fun x => D (s x)) := by
    funext x
    rw [sq]
    change (x+x)+1+1 = (x+1)+(x+1)
    ac_rfl
  have h : hammingDist (⇑(s^2*b)) (fun x => (s^2) (D x)) = hammingDist (⇑b) D :=
    hammingDist_comp (fun _ x => (s^2) x) (fun _ => (s^2).injective)
  have r : hammingDist (fun x => D (s x)) (⇑(b*s)) = hammingDist D (⇑b) :=
    reindex D (⇑b) s
  rw [eq] at h
  refine (hammingDist_triangle _ (fun x => D (s x)) _).trans ?_
  rw [h, r, hammingDist_comm D, two_mul]

open scoped Fin.CommRing in
private theorem shift_len [NeZero n] (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    len ((Equiv.addRight (1 : Fin n)) ^ k) = 1 := by
  let s : P n := Equiv.addRight 1
  have act (j : ℕ) (x : Fin n) : (s^j) x = x + (Nat.cast j : Fin n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change x + (Nat.cast j : Fin n) + 1 = x + (Nat.cast (j+1) : Fin n)
      rw [Nat.cast_succ, add_assoc]
  have ne (x : Fin n) : (s^k) x ≠ x := by
    rw [act]
    intro he
    have hz := add_left_cancel (he.trans (add_zero x).symm)
    exact hkn.not_ge (Nat.le_of_dvd hk (Fin.natCast_eq_zero.mp hz))
  change hammingDistNorm (s^k) 1 = 1
  simp [hammingDistNorm, hammingDist, ne, NeZero.ne n]

private theorem power_len [NeZero n] (f : P n) (i : ZMod 4) (z : ℤ)
    (hz : z ≠ 0) (hzn : z.natAbs < n) :
    len ((rot f (Equiv.addRight 1) i) ^ z) = 1 := by
  rw [rot, ← map_zpow, conj_len, inv_zpow, inv_len]
  cases z with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact shift_len k (Int.natAbs_pos.mpr hz) hzn
  | negSucc k =>
    rw [zpow_negSucc, inv_len]
    exact shift_len (k+1) (by omega) hzn

private def marked (w : W) : Prop :=
  ∃ (i : ZMod 4) (z : ℤ) (g : HigmanGroup),
    q w = g * (q (FreeGroup.of i))^z * g⁻¹

private theorem test_bound (w : W) :
    ∃ B : ℕ, ∀ (m : ℕ) [NeZero m], B < m → marked w → q w ≠ 1 →
      ∀ (f : P m) (η : ℝ), 0 ≤ η →
        let φ := FreeGroup.lift (rot f (Equiv.addRight 1))
        (∀ i, len (φ (rel i)) ≤ η) → 1 ≤ len (φ w) + B * η := by
  by_cases h : marked w ∧ q w ≠ 1
  · obtain ⟨⟨i, z, g, he⟩, hn⟩ := h
    have hz : z ≠ 0 := by
      intro h0
      apply hn
      simp [he, h0]
    have sur : Function.Surjective q := PresentedGroup.mk_surjective _
    obtain ⟨a, ha⟩ := sur g
    let v := a * (FreeGroup.of i)^z * a⁻¹
    have hv : q (w⁻¹ * v) = 1 := by
      rw [map_mul, map_inv, he]
      simp only [v, map_mul, map_inv, map_zpow, ha, inv_mul_cancel]
    obtain ⟨C, hc⟩ := kernel_bound _ hv
    refine ⟨max z.natAbs C, ?_⟩
    intro m _ hm _ _ f η hη φ hφ
    have hfull : len (φ v) = 1 := by
      simp only [φ, v, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
      rw [← MulAut.conj_apply, conj_len]
      exact power_len f i z hz (lt_of_le_of_lt (le_max_left _ _) hm)
    calc
      1 = len (φ w * φ (w⁻¹ * v)) := by rw [map_mul, map_inv, mul_inv_cancel_left, hfull]
      _ ≤ len (φ w) + len (φ (w⁻¹ * v)) := mul_len _ _
      _ ≤ len (φ w) + ↑(max z.natAbs C) * η := by
        exact add_le_add le_rfl ((hc m φ η hφ).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) hη))
  · exact ⟨0, fun _ _ _ hm hn => (h ⟨hm, hn⟩).elim⟩

private theorem build (h1 : H1) (h2 : H2) (B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ (m : ℕ) (_ : NeZero m), B < m ∧ ∃ f : P m,
      ∀ i, len (FreeGroup.lift (rot f (Equiv.addRight 1)) (rel i)) ≤ η := by
  obtain ⟨m, hm, hB, F, hret, hrec⟩ := h1 B (η/6) (by positivity)
  let s : P m := Equiv.addRight 1
  let D := fun x : Fin m => x+x
  obtain ⟨f, hf, hdist⟩ := h2 m F D s
  refine ⟨m, hm, hB, f, fun i => ?_⟩
  rw [rel_len _ _ hf, hammingDistNorm]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.out
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mpr
  have hle := (twice_error (f*s*f⁻¹)).trans (Nat.mul_le_mul_left 2 hdist)
  have he : (hammingDist (⇑(s^2 * (f*s*f⁻¹))) (⇑((f*s*f⁻¹)*s)) : ℝ) ≤
      2 * ((hammingDist (fun x => F (x+1)) (fun x => F x + F x) : ℝ) +
        2 * (hammingDist (F^[4]) id : ℝ)) := by
    change hammingDist (⇑(s^2 * (f*s*f⁻¹))) (⇑((f*s*f⁻¹)*s)) ≤
      2 * (hammingDist (fun x => F (x+1)) (fun x => F x + F x) +
        2 * hammingDist (F^[4]) id) at hle
    exact_mod_cast hle
  change (hammingDist (⇑(s^2 * (f*s*f⁻¹))) (⇑((f*s*f⁻¹)*s)) : ℝ) ≤ η * m
  linarith

theorem main : H1 → H2 → OMA.R_Green100_green_100_variants_higman_isSofic_R1.H1 := by
  classical
  intro h1 h2 T δ hδ
  choose B hB using test_bound
  let M := T.sup B
  let η := min δ (1 / (2 * ((M : ℝ) + 1)))
  have hη : 0 < η := by unfold η; positivity
  have hsmall : (M : ℝ) * η ≤ 1/2 := by
    have ha := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 1))).mp
      (show η ≤ 1 / (2 * ((M : ℝ) + 1)) from min_le_right _ _)
    linarith
  obtain ⟨m, hm, hM, f, hφ⟩ := build h1 h2 M η hη
  let φ := FreeGroup.lift (rot f (Equiv.addRight (1 : Fin m)))
  refine ⟨m, Nat.pos_of_ne_zero hm.out, φ, fun i => (hφ i).trans (min_le_left _ _), ?_⟩
  intro w hw hmark hn
  have hle : B w ≤ M := Finset.le_sup hw
  have hh := hB w m (lt_of_le_of_lt hle hM) hmark hn f η hη.le hφ
  have hbound := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hη.le).trans hsmall
  change 1 ≤ len (φ w) + (B w : ℝ) * η at hh
  change (1/4 : ℝ) ≤ len (φ w)
  linarith

end OMA.R_Green100_green_100_variants_higman_isSofic_R1_H1_R2
