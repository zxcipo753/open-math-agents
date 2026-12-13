import OMAReductions.R_Borsuk_borsuk_conjecture_four_R1
import Mathlib

/-!
# Uniform contraction from the directions of exact diameters

For a diameter endpoint x, consider the star of unit vectors x - y to its
partners. A single open region must contain the entire star, but may
contain no opposite pair. The regions need only work on the compact
set of endpoints. No radius of stability or contraction factor is given.

Normalize a putative sequence of obstructions into the unit ball.
A common ultrafilter keeps all finite distance tests synchronized.
If no colouring works at thresholds tending to one, each obstruction
has a point with a witness against each region. In the limit those
witnesses are all exact diameter partners, contradicting star containment.
-/

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1_H1_R2

open Filter Topology Metric Set

private def good (s : Finset (EuclideanSpace ℝ (Fin 4))) (r : ℝ) : Prop :=
  ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ r

private def boundedConfig (s : Finset (EuclideanSpace ℝ (Fin 4))) : Prop :=
  s.Nonempty ∧ (∀ x ∈ s, x ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 4))) 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1) ∧
    ¬ ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ s) ∧
      ∀ i j, i ≠ j → 19 / 20 < dist (p i) (p j)

private lemma normalize {r : ℝ} (h : ∀ s : Finset (EuclideanSpace ℝ (Fin 4)), boundedConfig s → good s r)
    (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ) (hd : 0 < d)
    (hb : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d)
    (ht : ¬ ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ s) ∧
      ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)) : good s (r * d) := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · exact ⟨fun _ => 0, by simp [he]⟩
  let T : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)) := fun x => d⁻¹ • (x - a)
  have scale (x y : (EuclideanSpace ℝ (Fin 4))) : dist (T x) (T y) = dist x y / d := by
    simp only [T, dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      div_eq_inv_mul]
  have bh : boundedConfig (s.image T) := by
    refine ⟨⟨T a, Finset.mem_image_of_mem _ ha⟩, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have e : T a = 0 := by simp [T]
      rw [mem_closedBall, ← e, scale, div_le_iff₀ hd, one_mul]
      exact hb x hx a ha
    · intro z hz w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      rw [scale, div_le_iff₀ hd, one_mul]
      exact hb x hx y hy
    · rintro ⟨p, hp, hsep⟩
      choose q hq eq using fun i => Finset.mem_image.mp (hp i)
      apply ht
      refine ⟨q, hq, fun i j hij => ?_⟩
      have e := hsep i j hij
      rwa [← eq i, ← eq j, scale, lt_div_iff₀ hd] at e
  obtain ⟨f, hf⟩ := h _ bh
  refine ⟨f ∘ T, fun x hx y hy he => ?_⟩
  have e := hf (T x) (Finset.mem_image_of_mem _ hx) (T y) (Finset.mem_image_of_mem _ hy) he
  rwa [scale, div_le_iff₀ hd] at e

private lemma witnesses {s : Finset (EuclideanSpace ℝ (Fin 4))} {r : ℝ} (h : ¬ good s r)
    (U : Fin 5 → Set (EuclideanSpace ℝ (Fin 4))) (hu : ∀ i, ∀ v ∈ U i, -v ∉ U i) :
    ∃ x ∈ s, ∀ i, ∃ y ∈ s, r < dist x y ∧ x - y ∉ U i := by
  classical
  by_contra! hn
  choose! f hf using hn
  apply h
  refine ⟨f, fun x hx y hy he => ?_⟩
  by_contra! hxy
  have e := hf y hy x hx (by rwa [dist_comm])
  rw [← he, ← neg_sub x y] at e
  exact hu _ _ (hf x hx y hy hxy) e

private def limits (u : Ultrafilter ℕ) (s : ℕ → Finset (EuclideanSpace ℝ (Fin 4))) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ f : ℕ → (EuclideanSpace ℝ (Fin 4)), (∀ n, f n ∈ s n) ∧ Tendsto f (↑u) (𝓝 x)}

private lemma compact_limits (u : Ultrafilter ℕ) (s : ℕ → Finset (EuclideanSpace ℝ (Fin 4)))
    (hs : ∀ n, boundedConfig (s n)) : IsCompact (limits u s) := by
  apply (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 4))) 1).of_isClosed_subset
  · apply isClosed_of_closure_subset
    intro x hx
    choose f hf hmin using fun n =>
      Finset.exists_min_image (s n) (fun y => dist y x) (hs n).1
    refine ⟨f, hf, Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    obtain ⟨y, ⟨g, hg, hy⟩, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    rw [dist_comm] at hxy
    filter_upwards [(hy.dist (tendsto_const_nhds (x := x))).eventually_lt_const hxy] with n hn
    exact lt_of_le_of_lt (hmin n _ (hg n)) hn
  · rintro x ⟨f, hf, ht⟩
    exact isClosed_closedBall.mem_of_tendsto ht
      (Eventually.of_forall fun n => (hs n).2.1 _ (hf n))

private lemma extract (u : Ultrafilter ℕ) {s : ℕ → Finset (EuclideanSpace ℝ (Fin 4))}
    (hs : ∀ n, boundedConfig (s n)) (f : ℕ → (EuclideanSpace ℝ (Fin 4))) (hf : ∀ n, f n ∈ s n) :
    ∃ x ∈ limits u s, Tendsto f (↑u) (𝓝 x) := by
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 4))) 1).ultrafilter_le_nhds
    (u.map f) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Eventually.of_forall fun n => (hs n).2.1 _ (hf n))
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x, ⟨f, hf, hx⟩, hx⟩

/-- Direction regions for a triangle-free diameter graph. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → K.Nonempty →
    (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) →
    (∀ x ∈ K, ∃ y ∈ K, dist x y = 1) →
    (¬ ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
      ∀ i j, i ≠ j → 19 / 20 < dist (p i) (p j)) →
    (¬ ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, dist a b = 1 ∧ dist b c = 1 ∧ dist c a = 1) →
    ∃ U : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)), (∀ i, IsOpen (U i)) ∧
      (∀ i, ∀ v ∈ U i, -v ∉ U i) ∧
      ∀ x ∈ K, ∃ i, ∀ y ∈ K, dist x y = 1 → x - y ∈ U i

/-- Direction regions for a core containing a unit equilateral triangle. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → K.Nonempty →
    (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) →
    (∀ x ∈ K, ∃ y ∈ K, dist x y = 1) →
    (¬ ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
      ∀ i j, i ≠ j → 19 / 20 < dist (p i) (p j)) →
    (∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, dist a b = 1 ∧ dist b c = 1 ∧ dist c a = 1) →
    ∃ U : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)), (∀ i, IsOpen (U i)) ∧
      (∀ i, ∀ v ∈ U i, -v ∉ U i) ∧
      ∀ x ∈ K, ∃ i, ∀ y ∈ K, dist x y = 1 → x - y ∈ U i

lemma regions (h₁ : H1) (h₂ : H2) (u : Ultrafilter ℕ) (s : ℕ → Finset (EuclideanSpace ℝ (Fin 4)))
    (hs : ∀ n, boundedConfig (s n)) :
    ∃ U : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)), (∀ i, IsOpen (U i)) ∧
      (∀ i, ∀ v ∈ U i, -v ∉ U i) ∧
      ∀ x ∈ limits u s, ∃ i, ∀ y ∈ limits u s, dist x y = 1 → x - y ∈ U i := by
  let L := limits u s
  have hd : ∀ x ∈ L, ∀ y ∈ L, dist x y ≤ 1 := by
    rintro x ⟨f, hf, hfx⟩ y ⟨g, hg, hgy⟩
    exact le_of_tendsto (hfx.dist hgy)
      (Eventually.of_forall fun n => (hs n).2.2.1 _ (hf n) _ (hg n))
  have ht : ¬ ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ L) ∧
      ∀ i j, i ≠ j → 19 / 20 < dist (p i) (p j) := by
    rintro ⟨p, hp, hsep⟩
    choose f hf hlim using hp
    have e : ∀ᶠ n in (↑u : Filter ℕ), ∀ i j, i ≠ j →
        19 / 20 < dist (f i n) (f j n) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      exact (((hlim i).dist (hlim j)).eventually_const_lt (hsep i j hij)).mono fun _ h _ => h
    obtain ⟨n, hn⟩ := e.exists
    exact (hs n).2.2.2 ⟨fun i => f i n, fun i => hf i n, hn⟩
  let K := {x ∈ L | ∃ y ∈ L, dist x y = 1}
  have sub : K ⊆ L := fun _ hx => hx.1
  have partner : ∀ x ∈ K, ∃ y ∈ K, dist x y = 1 := by
    rintro x ⟨hx, y, hy, e⟩
    exact ⟨y, ⟨hy, x, hx, (dist_comm y x).trans e⟩, e⟩
  have hc : IsCompact K := by
    have hl := compact_limits u s hs
    have eq : K = Prod.fst '' ((L ×ˢ L) ∩ {z : (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) | dist z.1 z.2 = 1}) := by
      ext x
      constructor
      · rintro ⟨hx, y, hy, he⟩
        exact ⟨(x, y), ⟨⟨hx, hy⟩, he⟩, rfl⟩
      · rintro ⟨⟨z, y⟩, ⟨⟨hz, hy⟩, he⟩, rfl⟩
        exact ⟨hz, y, hy, he⟩
    rw [eq]
    exact ((hl.prod hl).inter_right
      (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)).image continuous_fst
  by_cases ne : K.Nonempty
  · have dK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1 :=
      fun x hx y hy => hd x (sub hx) y (sub hy)
    have tK : ¬ ∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ K) ∧
        ∀ i j, i ≠ j → 19 / 20 < dist (p i) (p j) :=
      fun ⟨p, hp, h⟩ => ht ⟨p, fun i => sub (hp i), h⟩
    obtain ⟨U, ho, hu, hstar⟩ := Classical.byCases
      (h₂ K hc ne dK partner tK) (h₁ K hc ne dK partner tK)
    refine ⟨U, ho, hu, fun x hx => ?_⟩
    by_cases h : x ∈ K
    · obtain ⟨i, hi⟩ := hstar x h
      exact ⟨i, fun y hy e => hi y ⟨hy, x, hx, (dist_comm y x).trans e⟩ e⟩
    · exact ⟨0, fun y hy e => (h ⟨hx, y, hy, e⟩).elim⟩
  · exact ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ _ h => h.elim,
      fun x hx => ⟨0, fun y hy e => (ne ⟨x, hx, y, hy, e⟩).elim⟩⟩

theorem main : H1 → H2 → OMA.R_Borsuk_borsuk_conjecture_four_R1.H1 := by
  classical
  intro h₁ h₂
  let r (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 ≤ r n ∧ r n < 1 := by
    unfold r
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simp))
    · exact sub_lt_self _ (by positivity)
  suffices ∃ n, ∀ s : Finset (EuclideanSpace ℝ (Fin 4)), boundedConfig s → good s (r n) by
    obtain ⟨n, hn⟩ := this
    exact ⟨r n, (hr n).1, (hr n).2, normalize hn⟩
  by_contra! h
  choose s hs bad using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have lim : Tendsto r (↑u) (𝓝 1) := by
    have e := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at e
    exact e.mono_left (Ultrafilter.of_le atTop)
  obtain ⟨U, ho, hu, star⟩ := regions h₁ h₂ u s hs
  choose x hx fail using fun n => witnesses (bad n) U hu
  obtain ⟨a, ha, tx⟩ := extract u hs x hx
  obtain ⟨i, hi⟩ := star a ha
  choose y hy far miss using fun n => fail n i
  obtain ⟨b, hb, ty⟩ := extract u hs y hy
  have he : dist a b = 1 := le_antisymm
    (le_of_tendsto (tx.dist ty)
      (Eventually.of_forall fun n => (hs n).2.2.1 _ (hx n) _ (hy n)))
    (le_of_tendsto_of_tendsto lim (tx.dist ty) (Eventually.of_forall fun n => (far n).le))
  obtain ⟨n, hn⟩ := ((tx.sub ty).eventually_mem ((ho i).mem_nhds (hi b hb he))).exists
  exact miss n hn

end OMA.R_Borsuk_borsuk_conjecture_four_R1_H1_R2
