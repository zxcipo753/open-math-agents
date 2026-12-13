import OMAReductions.R_Green100_green_100_variants_higman_isSofic_R1

/-!
A modular recurrence supplies four cyclically conjugate translations.
The inverse of the second translation acts almost as doubling, so the
first defining relation fails on at most twice the recurrence error.
Conjugating rotates this estimate through all four relations.

A finite test set requires only finitely many exponents and finitely
many normal closure witnesses. The modulus controls the former and
the recurrence error controls the latter.
-/

open Green100
open scoped Fin.CommRing

namespace OMA.R_Green100_green_100_variants_higman_isSofic_R1_H1_R1

private abbrev Word := FreeGroup (ZMod 4)
private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Approximate period four and a backwards doubling recurrence.
There is no bijectivity requirement on the function. -/
def H1 : Prop :=
  ∀ (B : ℕ) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (_ : NeZero n) (f : Fin n → Fin n), B < n ∧
      (hammingDist (f^[4]) id : ℝ) ≤ ε * n ∧
      (hammingDist (fun x => f (x - 1)) (fun x => f x + f x) : ℝ) ≤ ε * n

/-- Repair a finite dynamical system to a permutation of bounded period,
changing at most the points that fail the period test. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < k → ∀ f : Fin n → Fin n,
    ∃ u : Equiv.Perm (Fin n), u ^ k = 1 ∧ hammingDist (⇑u) f ≤ hammingDist (f^[k]) id

variable {n : ℕ}

private lemma reindex (a b : Fin n → Fin n) (v : Perm n) :
    hammingDist (fun i => a (v i)) (fun i => b (v i)) = hammingDist a b := by
  classical
  unfold hammingDist
  refine Finset.card_bij (fun i _ => v i) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · exact fun _ _ _ _ he => v.injective he
  · intro i hi
    exact ⟨v.symm i, by simpa using hi, v.apply_symm_apply i⟩

private lemma post (a b c : Fin n → Fin n) :
    hammingDist (fun i => c (a i)) (fun i => c (b i)) ≤ hammingDist a b := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact fun h => hi (congrArg c h)

private lemma left (a b c : Perm n) :
    hammingDistNorm (c*a) (c*b) = hammingDistNorm a b := by
  have h : hammingDist (fun i => c (a i)) (fun i => c (b i)) = hammingDist (⇑a) (⇑b) :=
    hammingDist_comp (fun _ i => c i) (fun _ => c.injective)
  exact congrArg (fun d : ℕ => (d : ℝ) / n) h

private lemma right (a b c : Perm n) :
    hammingDistNorm (a*c) (b*c) = hammingDistNorm a b :=
  congrArg (fun d : ℕ => (d : ℝ) / n) (reindex a b c)

private lemma tri (a b c : Perm n) :
    hammingDistNorm a c ≤ hammingDistNorm a b + hammingDistNorm b c := by
  unfold hammingDistNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle (⇑a) (⇑b) (⇑c))
    (Nat.cast_nonneg _)

private lemma diff (a b : Perm n) :
    hammingDistNorm (a*b⁻¹) 1 = hammingDistNorm a b := by
  simpa only [mul_inv_cancel] using right a b b⁻¹

private lemma conj (a b : Perm n) :
    hammingDistNorm (MulAut.conj a b) 1 = hammingDistNorm b 1 := by
  rw [MulAut.conj_apply, diff]
  simpa using left b 1 a

private lemma inv (a : Perm n) :
    hammingDistNorm a⁻¹ 1 = hammingDistNorm a 1 := by
  have h := right a⁻¹ 1 a
  rw [inv_mul_cancel, one_mul] at h
  rw [← h, hammingDistNorm, hammingDistNorm, hammingDist_comm]

private lemma prod_bound (a b : Perm n) :
    hammingDistNorm (a*b) 1 ≤ hammingDistNorm a 1 + hammingDistNorm b 1 := by
  apply (tri _ b _).trans
  exact add_le_add_left (by simpa using (right a 1 b).le) _

private def rel (i : ZMod 4) : Word :=
  (FreeGroup.of (i+1))⁻¹ * FreeGroup.of i * FreeGroup.of (i+1) * (FreeGroup.of i ^ 2)⁻¹

private def π : Word →* HigmanGroup := PresentedGroup.mk (Set.range rel)

/-- A fixed identity in the presentation costs a fixed multiple of the relation error. -/
private lemma area (w : Word) (hw : π w = 1) :
    ∃ k : ℕ, ∀ (n : ℕ) (φ : Word →* Perm n) (η : ℝ), 0 ≤ η →
      (∀ i, hammingDistNorm (φ (rel i)) 1 ≤ η) → hammingDistNorm (φ w) 1 ≤ k * η := by
  have h : w ∈ Subgroup.normalClosure (Set.range rel) := PresentedGroup.mk_eq_one_iff.mp hw
  clear hw
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    refine ⟨1, fun n φ η _ he => ?_⟩
    rw [map_mul, map_mul, map_inv, ← MulAut.conj_apply, conj, Nat.cast_one, one_mul]
    exact he i
  | one => exact ⟨0, fun _ _ _ _ _ => by simp [hammingDistNorm]⟩
  | inv x _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, fun n φ η hη he => by rw [map_inv, inv]; exact hk n φ η hη he⟩
  | mul x y _ _ ih jh =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := jh
    refine ⟨k+l, fun n φ η hη he => ?_⟩
    rw [map_mul, Nat.cast_add, add_mul]
    exact (prod_bound _ _).trans (add_le_add (hk n φ η hη he) (hl n φ η hη he))

private def shift (n : ℕ) [NeZero n] : Perm n := Equiv.addRight 1

private lemma shift_move [NeZero n] (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    hammingDistNorm (shift n ^ k) 1 = 1 := by
  have step (m : ℕ) (x : Fin n) : (shift n ^ m) x = x + (m : Fin n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
      rfl
  have h (x : Fin n) : (shift n ^ k) x ≠ x := by
    rw [step, ne_eq, add_eq_left, Fin.natCast_eq_zero]
    exact Nat.not_dvd_of_pos_of_lt hk hkn
  simp [hammingDistNorm, hammingDist, h, NeZero.ne n]

private lemma shift_z [NeZero n] (z : ℤ) (hz : z ≠ 0) (hzn : z.natAbs < n) :
    hammingDistNorm (shift n ^ z) 1 = 1 := by
  cases z with
  | ofNat k => exact by simpa using shift_move k (Nat.pos_of_ne_zero fun e => hz (by rw [e]; rfl)) hzn
  | negSucc k =>
    rw [zpow_negSucc, inv]
    exact shift_move (k+1) (by omega) hzn

private lemma backward [NeZero n] (x : Fin n) : (shift n)⁻¹ x = x - 1 := by
  apply (shift n).injective
  change shift n ((shift n).symm x) = _
  rw [(shift n).apply_symm_apply x]
  exact (sub_add_cancel x 1).symm

private lemma repair [NeZero n] (u : Perm n) (f : Fin n → Fin n) :
    hammingDist (fun x => u (x - 1)) (fun x => u x + u x) ≤
      hammingDist (⇑u) f + hammingDist (fun x => f (x - 1)) (fun x => f x + f x) +
        hammingDist (⇑u) f := by
  apply (hammingDist_triangle _ (fun x => f x + f x) _).trans
  apply add_le_add
  · apply (hammingDist_triangle _ (fun x => f (x - 1)) _).trans
    have h := reindex u f (shift n)⁻¹
    simp only [backward] at h
    exact add_le_add h.le le_rfl
  · rw [hammingDist_comm]
    exact post u f (fun x => x + x)

private lemma base_relation [NeZero n] (u : Perm n) :
    let a := shift n
    let b := MulAut.conj u a
    hammingDistNorm (b⁻¹ * a * b * (a^2)⁻¹) 1 ≤
      2 * (hammingDist (fun x => u (x-1)) (fun x => u x + u x) : ℝ) / n := by
  intro a b
  let D := fun x : Fin n => x + x
  have hD : hammingDist (⇑b⁻¹) D =
      hammingDist (fun x => u (x-1)) (fun x => u x + u x) := by
    rw [← reindex (⇑b⁻¹) D u]
    have hb (i : Fin n) : b⁻¹ (u i) = u (i-1) := by
      dsimp only [b]
      rw [← map_inv, MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact congrArg (fun x => u (a⁻¹ x)) (u.symm_apply_apply i) |>.trans
        (congrArg u (backward i))
    simp only [hb, D]
  have ha (x : Fin n) : D (a x) = (a^2) (D x) := by
    rw [pow_two, Equiv.Perm.mul_apply]
    change x + 1 + (x + 1) = x + x + 1 + 1
    abel
  rw [diff, ← right _ _ b⁻¹, mul_assoc (b⁻¹ * a), mul_inv_cancel, mul_one]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [two_mul, ← hD]
  have h₁ := reindex (⇑b⁻¹) D a
  have h₂ := post D (⇑b⁻¹) (⇑(a^2))
  rw [hammingDist_comm D (⇑b⁻¹)] at h₂
  have h := hammingDist_triangle (⇑(b⁻¹ * a)) (fun i => D (a i)) (⇑(a^2 * b⁻¹))
  simp_rw [ha] at h h₁
  exact_mod_cast h.trans (add_le_add h₁.le h₂)

private def mark [NeZero n] (u : Perm n) (i : ZMod 4) : Perm n :=
  MulAut.conj (u ^ i.val) (shift n)

private lemma cycle_step [NeZero n] (u : Perm n) (hu : u^4 = 1) (i : ZMod 4) :
    mark u (i+1) = MulAut.conj (u ^ i.val) (MulAut.conj u (shift n)) := by
  have eq : u ^ (i+1).val = u ^ i.val * u := by
    rw [ZMod.val_add, show (1 : ZMod 4).val = 1 by decide, ← pow_succ]
    have hi := ZMod.val_lt i
    by_cases h : i.val+1 < 4
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i.val+1 = 4 by omega]
      simpa using hu.symm
  rw [mark, eq, map_mul]
  rfl

private lemma relations [NeZero n] (u : Perm n) (hu : u^4 = 1) (i : ZMod 4) :
    hammingDistNorm (FreeGroup.lift (mark u) (rel i)) 1 ≤
      2 * (hammingDist (fun x => u (x-1)) (fun x => u x + u x) : ℝ) / n := by
  simp only [rel, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, cycle_step u hu i]
  have h := base_relation u
  dsimp only at h
  rw [← conj (u^i.val) _] at h
  simp only [map_mul, map_inv, map_pow] at h
  simpa only [mark, map_pow] using h

private def test (w : Word) : Prop :=
  (∃ (i : ZMod 4) (z : ℤ) (g : HigmanGroup), π w = g * π (FreeGroup.of i)^z * g⁻¹) ∧
    π w ≠ 1

private lemma one_test (w : Word) :
    ∃ k : ℕ, ∀ (n : ℕ) [NeZero n], k < n → ∀ (u : Perm n) (η : ℝ), 0 ≤ η →
      (∀ i, hammingDistNorm (FreeGroup.lift (mark u) (rel i)) 1 ≤ η) →
      test w → 1 ≤ k * η + hammingDistNorm (FreeGroup.lift (mark u) w) 1 := by
  by_cases ht : test w
  · obtain ⟨⟨i, z, g, hw⟩, hn⟩ := ht
    have hz : z ≠ 0 := by
      rintro rfl
      exact hn (by simpa using hw)
    have hs : Function.Surjective π := PresentedGroup.mk_surjective _
    obtain ⟨v, rfl⟩ := hs g
    let y := v * FreeGroup.of i ^ z * v⁻¹
    have hy : π (y * w⁻¹) = 1 := by simp [y, hw]
    obtain ⟨c, hc⟩ := area _ hy
    refine ⟨max c z.natAbs, ?_⟩
    intro n _ hk u η hη he _
    let φ := FreeGroup.lift (mark u)
    have hm : hammingDistNorm (φ y) 1 = 1 := by
      dsimp only [φ, y]
      rw [map_mul, map_mul, map_inv, ← MulAut.conj_apply, conj, map_zpow,
        FreeGroup.lift_apply_of, mark, ← map_zpow, conj]
      exact shift_z z hz (lt_of_le_of_lt (le_max_right _ _) hk)
    have hh := hc n φ η hη he
    rw [map_mul, map_inv, diff] at hh
    rw [← hm]
    apply (tri _ (φ w) _).trans
    exact add_le_add (hh.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_max_left _ _)) hη)) le_rfl
  · exact ⟨0, fun _ _ _ _ _ _ _ h => (ht h).elim⟩

theorem main : H1 → H2 → OMA.R_Green100_green_100_variants_higman_isSofic_R1.H1 := by
  intro hrec hfix T δ hδ
  choose k hk using one_test
  let B := T.sup k
  let η := min δ (1 / (2 * ((B : ℝ) + 1)))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n, hn, f, hBn, hperiod, hdouble⟩ := hrec B (η / 6) (by positivity)
  obtain ⟨u, hu, hclose⟩ := hfix n 4 (by decide) f
  have hn' : 0 < n := Nat.pos_of_ne_zero hn.out
  have he (i : ZMod 4) : hammingDistNorm (FreeGroup.lift (mark u) (rel i)) 1 ≤ η := by
    apply (relations u hu i).trans
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    have hc : (hammingDist (⇑u) f : ℝ) ≤ η / 6 * n :=
      (Nat.cast_le.mpr hclose).trans hperiod
    have hr := Nat.cast_le (α := ℝ) |>.mpr (repair u f)
    push_cast at hr
    linarith
  refine ⟨n, hn', FreeGroup.lift (mark u), fun i => (he i).trans (min_le_left _ _), ?_⟩
  intro w hw htype hne
  have hkw : k w ≤ B := Finset.le_sup (f := k) hw
  have h := hk w n (hkw.trans_lt hBn) u η hη.le he ⟨htype, hne⟩
  have hcap : η * (2 * ((B : ℝ) + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hle : (k w : ℝ) * η ≤ B * η :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkw) hη.le
  change (1/4 : ℝ) ≤ hammingDistNorm (FreeGroup.lift (mark u) w) 1
  linarith

end OMA.R_Green100_green_100_variants_higman_isSofic_R1_H1_R1
