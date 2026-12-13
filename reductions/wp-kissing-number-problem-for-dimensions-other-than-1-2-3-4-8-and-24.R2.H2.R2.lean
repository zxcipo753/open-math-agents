import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2

/-!
# Integer box tests for odd spherical codes

Join two centers if their inner product is less than -10/3. After
moving one of them to twice the first coordinate vector, its neighbors
have height below -5/3. There cannot be three: their sum would have
norm above five but squared norm at most 24. Thus an odd code either
has an isolated pole or has a pole with exactly two neighbors.

Remove the pole and scale by 3q before flooring coordinates. The
height cut falls on a box boundary, so no membership information is
lost there. Pair distances are bounded using the extreme coordinate
differences of boxes. The second test also retains a covering condition
on all boxes outside the polar cap. Each test can use its own mesh.
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open Finset
open scoped InnerProductSpace

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d n : ℕ}

/-- Squared distance upper bound from unit box indices. -/
private def upper (u v : Fin d → ℤ) : ℤ :=
  ∑ k, (|u k - v k| + 1)^2

/-- Squared distance lower bound from the origin. -/
private def lower (u : Fin d → ℤ) : ℤ :=
  ∑ k, (max 0 (|u k| - 1))^2

/-- Candidate boxes for all centers other than the pole. -/
private def boxes (q : ℤ) (z : Fin n → Fin (d+1) → ℤ) : Prop :=
  (∀ i, (∀ k, |z i k| ≤ 6*q) ∧ z i 0 ≤ 3*q ∧
    lower (z i) ≤ 36*q^2 ∧ 36*q^2 ≤ upper (z i) 0) ∧
  ∀ i j, i ≠ j → 36*q^2 ≤ upper (z i) (z j)

/-- Transverse dimension and number of centers left after removing the pole. -/
private def sizes (d n : ℕ) : Prop :=
  (d = 4 ∧ n = 40) ∨ (d = 5 ∧ n = 72) ∨ (d = 6 ∧ n = 126)

private noncomputable def cell (q : ℤ) (x : E d) : Fin d → ℤ :=
  fun k => ⌊3 * (q : ℝ) * x k⌋

private lemma far (q : ℤ) (x y : E d) :
    9 * (q : ℝ)^2 * dist x y ^ 2 ≤ (upper (cell q x) (cell q y) : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, mul_sum]
  unfold upper cell
  push_cast
  refine sum_le_sum fun k _ => ?_
  change 9 * (q : ℝ)^2 * (x k - y k)^2 ≤ _
  rw [show 9 * (q : ℝ)^2 * (x k - y k)^2 =
    (3 * (q : ℝ) * x k - 3 * q * y k)^2 by ring]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ |(⌊3 * (q : ℝ) * x k⌋ : ℝ) -
    (⌊3 * (q : ℝ) * y k⌋ : ℝ)| + 1)]
  apply abs_le.mpr
  have step (a b : ℝ) : a - b ≤ |(⌊a⌋ : ℝ) - ⌊b⌋| + 1 := by
    linarith [Int.lt_floor_add_one a, Int.floor_le b, le_abs_self ((⌊a⌋ : ℝ) - ⌊b⌋)]
  refine ⟨?_, step _ _⟩
  have h := step (3 * (q : ℝ) * y k) (3 * q * x k)
  rw [abs_sub_comm] at h
  linarith

private lemma shell (q : ℤ) (x : E d) (hx : ‖x‖ = 2) :
    lower (cell q x) ≤ 36*q^2 ∧ 36*q^2 ≤ upper (cell q x) 0 := by
  constructor
  · have h : (lower (cell q x) : ℝ) ≤ 9 * (q : ℝ)^2 * ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
      unfold lower cell
      push_cast
      refine sum_le_sum fun k _ => ?_
      rw [show 9 * (q : ℝ)^2 * (x k)^2 = |3 * (q : ℝ) * x k|^2 by rw [sq_abs]; ring]
      apply pow_le_pow_left₀ (le_max_left _ _)
      refine max_le (abs_nonneg _) (sub_le_iff_le_add.mpr ?_)
      generalize 3 * (q : ℝ) * x k = a
      exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one a, neg_le_abs a],
        by linarith [Int.floor_le a, le_abs_self a]⟩
    rw [hx, show 9 * (q : ℝ)^2 * 2^2 = 36 * (q : ℝ)^2 by ring] at h
    exact_mod_cast h
  · have h := far q x 0
    have e : cell q (0 : E d) = 0 := by ext; simp [cell]
    rw [e, dist_zero_right, hx, show 9 * (q : ℝ)^2 * 2^2 = 36 * (q : ℝ)^2 by ring] at h
    exact_mod_cast h

private lemma coord (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma discretize {q : ℤ} (hq : 1 ≤ q) (x : Fin n → E (d+1))
    (hx : ∀ i, ‖x i‖ = 2) (hs : ∀ i, x i 0 ≤ 1)
    (hd : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)) :
    boxes q (fun i => cell q (x i)) ∧
    (∀ i, cell q (x i) 0 < -5*q ↔ x i 0 < -5/3) ∧
    ∀ i j, ⟪x i, x j⟫_ℝ < -10/3 → 132*q^2 ≤ upper (cell q (x i)) (cell q (x j)) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨⟨fun i => ⟨?_, ?_, shell q _ (hx i)⟩, ?_⟩, ?_, ?_⟩
  · intro k
    have h := coord (x i) k
    rw [hx] at h
    obtain ⟨l, u⟩ := abs_le.mp h
    apply abs_le.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      nlinarith
    · apply Int.floor_le_iff.mpr
      push_cast
      nlinarith
  · apply Int.floor_le_iff.mpr
    push_cast
    nlinarith [hs i]
  · intro i j hij
    have h := far q (x i) (x j)
    have t : 36 * (q : ℝ)^2 ≤ (upper (cell q (x i)) (cell q (x j)) : ℝ) := by
      apply le_trans _ h
      nlinarith [mul_nonneg (sq_nonneg (q : ℝ))
        (show 0 ≤ dist (x i) (x j)^2 - 4 by nlinarith [hd i j hij])]
    exact_mod_cast t
  · intro i
    unfold cell
    rw [Int.floor_lt]
    push_cast
    constructor <;> intro h <;> nlinarith
  · intro i j h
    have t := far q (x i) (x j)
    have e : 44 / 3 ≤ dist (x i) (x j)^2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hx, hx]
      linarith
    have r : 132 * (q : ℝ)^2 ≤ (upper (cell q (x i)) (cell q (x j)) : ℝ) := by
      apply le_trans _ t
      nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (q : ℝ))]
    exact_mod_cast r

private lemma cap (x : Fin n → E (d+1)) (hx : ∀ i, ‖x i‖ = 2)
    (hs : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 2)
    (a b : Fin n) (hab : a ≠ b) (ha : x a 0 < -5/3) (hb : x b 0 < -5/3) :
    ∀ i, x i 0 < -5/3 ↔ i = a ∨ i = b := by
  intro i
  refine ⟨fun hi => ?_, ?_⟩
  · by_contra! h
    have hsum : ‖x i + x a + x b‖^2 ≤ 24 := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hx, hx, hx]
      linarith [hs i a h.1, hs i b h.2, hs a b hab]
    have ht := (abs_le.mp (coord (x i + x a + x b) 0)).1
    change -‖x i + x a + x b‖ ≤ x i 0 + x a 0 + x b 0 at ht
    have hgt : 5 < ‖x i + x a + x b‖ := by linarith
    nlinarith
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

private lemma parity (G : SimpleGraph (Fin (n+1))) (hn : Even n) :
    (∃ p, ∀ i, ¬ G.Adj p i) ∨
    ((∀ i, ∃ j, G.Adj i j) ∧ ∃ p a b, a ≠ b ∧ G.Adj p a ∧ G.Adj p b) := by
  classical
  by_cases hz : ∃ p, ∀ i, ¬ G.Adj p i
  · exact Or.inl hz
  push Not at hz
  refine Or.inr ⟨hz, ?_⟩
  by_contra h
  have one (p : Fin (n+1)) : G.degree p = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    obtain ⟨a,ha⟩ := hz p
    apply card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext b
    rw [SimpleGraph.mem_neighborFinset, mem_singleton]
    exact ⟨fun hb => Classical.byContradiction fun ne => h ⟨p,b,a,ne,hb,ha⟩, fun e => e.symm ▸ ha⟩
  have he := G.even_card_odd_degree_vertices
  simp only [one, odd_one, filter_true, card_univ, Fintype.card_fin] at he
  rw [Nat.even_iff] at hn he
  omega

/-- Exclude a clique of boxes in the closed height band. -/
def H1 : Prop :=
  ∀ d n : ℕ, ((d = 4 ∧ n = 40) ∨ (d = 5 ∧ n = 72) ∨ (d = 6 ∧ n = 126)) → ∃ q : ℤ, 1 ≤ q ∧
    ∀ z : Fin n → Fin (d+1) → ℤ,
      (∀ i, (∀ k, |z i k| ≤ 6*q) ∧ z i 0 ≤ 3*q ∧
        (∑ k, (max 0 (|z i k| - 1))^2) ≤ 36*q^2 ∧
        36*q^2 ≤ ∑ k, (|z i k - (0 : ℤ)| + 1)^2) →
      (∀ i j, i ≠ j → 36*q^2 ≤ ∑ k, (|z i k - z j k| + 1)^2) → (∀ i, -5*q ≤ z i 0) → False

/-- Exclude two cap boxes together with a band in which every box
has a possible far partner among the remaining boxes. -/
def H2 : Prop :=
  ∀ d n : ℕ, ((d = 4 ∧ n = 40) ∨ (d = 5 ∧ n = 72) ∨ (d = 6 ∧ n = 126)) → ∃ q : ℤ, 1 ≤ q ∧
    ∀ z : Fin n → Fin (d+1) → ℤ,
      (∀ i, (∀ k, |z i k| ≤ 6*q) ∧ z i 0 ≤ 3*q ∧
        (∑ k, (max 0 (|z i k| - 1))^2) ≤ 36*q^2 ∧
        36*q^2 ≤ ∑ k, (|z i k - (0 : ℤ)| + 1)^2) →
      (∀ i j, i ≠ j → 36*q^2 ≤ ∑ k, (|z i k - z j k| + 1)^2) →
      (∃ a b, a ≠ b ∧ ∀ i, z i 0 < -5*q ↔ i = a ∨ i = b) →
      (∀ i, -5*q ≤ z i 0 → ∃ j, i ≠ j ∧ 132*q^2 ≤ (∑ k, (|z i k - z j k| + 1)^2)) → False

theorem main : H1 → H2 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2.H2 := by
  intro h₁ h₂
  have bound {d n : ℕ} (hsize : sizes d n) :
      kissingNumber (d+1) ≤ n := by
    classical
    unfold kissingNumber
    apply csSup_le
    · exact ⟨0, Fin.elim0, (fun i => Fin.elim0 i), fun i => Fin.elim0 i⟩
    intro m hm
    obtain ⟨c,hc⟩ := hm
    by_contra! large
    let f := Fin.castLE (show n+1 ≤ m from large)
    let u : Fin (n+1) → E (d+1) := fun i => c (f i)
    have hu (i) : ‖u i‖ = 2 := hc.1 _
    have hd (i j) (h : i ≠ j) : 2 ≤ dist (u i) (u j) :=
      hc.2 _ _ (fun e => h (Fin.ext (congrArg (@Fin.val m) e)))
    have hs (i j) (h : i ≠ j) : ⟪u i, u j⟫_ℝ ≤ 2 := by
      have ht := hd i j h
      rw [dist_eq_norm] at ht
      have he := norm_sub_sq_real (u i) (u j)
      rw [hu, hu] at he
      nlinarith
    let G : SimpleGraph (Fin (n+1)) := {
      Adj := fun i j => ⟪u i, u j⟫_ℝ < -10/3
      symm := by constructor; intro i j h; rwa [real_inner_comm]
      loopless := by
        constructor
        intro i
        rw [real_inner_self_eq_norm_sq, hu]
        norm_num }
    have hn : Even n := by
      unfold sizes at hsize
      rw [Nat.even_iff]
      omega
    obtain ⟨p, hcase⟩ : ∃ p, (∀ i, ¬ G.Adj p i) ∨
        ((∀ i, ∃ j, G.Adj i j) ∧ ∃ a b, a ≠ b ∧ G.Adj p a ∧ G.Adj p b) := by
      rcases parity G hn with ⟨p,hp⟩ | ⟨hall,p,hp⟩
      · exact ⟨p, Or.inl hp⟩
      · exact ⟨p, Or.inr ⟨hall,hp⟩⟩
    let axis : E (d+1) := EuclideanSpace.single 0 2
    have he : ‖u p‖ = ‖axis‖ := by
      rw [hu]
      simp [axis]
    let R : E (d+1) ≃ₗᵢ[ℝ] E (d+1) :=
      (Submodule.span ℝ ({u p - axis} : Set (E (d+1))))ᗮ.reflection
    have hr : R (u p) = axis := Submodule.reflection_sub he
    let x : Fin n → E (d+1) := fun i => R (u (p.succAbove i))
    have hx (i) : ‖x i‖ = 2 := by unfold x; rw [R.norm_map, hu]
    have hg (i j) : ⟪x i, x j⟫_ℝ = ⟪u (p.succAbove i), u (p.succAbove j)⟫_ℝ :=
      R.inner_map_map _ _
    have hheight (i) : ⟪u p, u (p.succAbove i)⟫_ℝ = 2 * x i 0 := by
      rw [← R.inner_map_map, hr]
      simp [axis, EuclideanSpace.inner_single_left, x]
    have cut (i) : G.Adj p (p.succAbove i) ↔ x i 0 < -5/3 := by
      change ⟪u p, u (p.succAbove i)⟫_ℝ < -10/3 ↔ _
      rw [hheight]
      constructor <;> intro h <;> linarith
    have top (i) : x i 0 ≤ 1 := by
      have h := hs p (p.succAbove i) (p.succAbove_ne i).symm
      rw [hheight] at h
      linarith
    have sep (i j) (h : i ≠ j) : 2 ≤ dist (x i) (x j) := by
      unfold x
      rw [R.isometry.dist_eq]
      exact hd _ _ (Fin.succAbove_right_injective.ne h)
    rcases hcase with h | ⟨hall,a,b,hab,ha,hb⟩
    · obtain ⟨q,hq,test⟩ := h₁ d n hsize
      obtain ⟨hz,hh,_⟩ := discretize hq x hx top sep
      exact test _ hz.1 hz.2 (fun i => le_of_not_gt fun ht => h _ ((cut i).mpr ((hh i).mp ht)))
    · obtain ⟨q,hq,test⟩ := h₂ d n hsize
      obtain ⟨hz,hh,hfar⟩ := discretize hq x hx top sep
      obtain ⟨a',rfl⟩ := Fin.exists_succAbove_eq ha.ne.symm
      obtain ⟨b',rfl⟩ := Fin.exists_succAbove_eq hb.ne.symm
      have hs' (i j) (h : i ≠ j) : ⟪x i, x j⟫_ℝ ≤ 2 := by
        rw [hg]
        exact hs _ _ (Fin.succAbove_right_injective.ne h)
      have hc' := cap x hx hs' a' b' (fun e => hab (congrArg _ e))
        ((cut a').mp ha) ((cut b').mp hb)
      refine test _ hz.1 hz.2 ⟨a',b',fun e => hab (congrArg _ e),fun i => (hh i).trans (hc' i)⟩ ?_
      intro i hi
      obtain ⟨j,hj⟩ := hall (p.succAbove i)
      have ne : j ≠ p := by
        rintro rfl
        exact (not_lt_of_ge hi) ((hh i).mpr ((cut i).mp hj.symm))
      obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq ne
      refine ⟨j', fun e => hj.ne (congrArg _ e), hfar i j' ?_⟩
      rw [hg]
      exact hj
  exact ⟨bound (d := 4) (Or.inl ⟨rfl,rfl⟩),
    bound (d := 5) (Or.inr (Or.inl ⟨rfl,rfl⟩)),
    bound (d := 6) (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2

