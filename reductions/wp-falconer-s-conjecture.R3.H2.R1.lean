import OMAReductions.R_wp_falconer_s_conjecture_R3

/-!
# Finite energy and near coincidences of distances

H1 asks for finite samples with bounded average truncated energy along
arbitrarily fine scales. Removing points with high potential leaves at
least half the sample and gives simultaneous ball bounds at every radius
above the cutoff.

H2 is purely finite. It allows a different selection of ordered pairs at
each scale and imposes no density requirement on that selection. Thus
large multiplicities of a few exceptional distances need not enter the
estimate. Counting pairs of edges in the same interval bounds the sum of
squared interval occupancies. This gives a uniform lower bound on the
length of every open neighborhood of the compact distance set.
-/

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R1

open MeasureTheory Metric Finset OMA.S_wp_falconer_s_conjecture
open scoped ENNReal Classical

/-- A finite sampling problem with a diagonal term cut off at the sampling scale. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 γ → μH[1] (S ∩ Set.range γ) = 0) →
    (d : ℝ≥0∞) / 2 < dimH S →
    ∃ s C : ℝ, (d : ℝ) / 2 < s ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
        ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.Nonempty ∧ (↑P : Set _) ⊆ S ∧
          ∑ x ∈ P, (∑ y ∈ P, 1 / (max δ (dist x y)) ^ s) ≤
          C * (P.card : ℝ) ^ 2

/-- An estimate on near coincidences among selected ordered pairs of a finite set. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ s B R : ℝ, (d : ℝ) / 2 < s → 0 < B → 0 < R →
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.Nonempty → (∀ x ∈ A, ‖x‖ ≤ R) →
      (∀ x ∈ A, ∀ r : ℝ, δ ≤ r →
        ((A.filter fun y => dist x y ≤ r).card : ℝ) ≤ B * A.card * r ^ s) →
      ∃ G : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), G.Nonempty ∧ G ⊆ A ×ˢ A ∧
        (∑ p ∈ G, ((G.filter fun q => |dist q.1 q.2 - dist p.1 p.2| < δ).card : ℝ)) ≤
          K * δ * (G.card : ℝ) ^ 2

theorem prune {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} {δ s C : ℝ}
    (hP : P.Nonempty) (hδ : 0 < δ) (hs : 0 ≤ s) (hC : 0 < C)
    (h : ∑ x ∈ P, (∑ y ∈ P, 1 / (max δ (dist x y)) ^ s) ≤
          C * (P.card : ℝ) ^ 2) :
    ∃ A ⊆ P, P.card ≤ 2 * A.card ∧
      ∀ x ∈ A, ∀ r : ℝ, δ ≤ r →
        ((A.filter fun y => dist x y ≤ r).card : ℝ) ≤ 4 * C * A.card * r ^ s := by
  let v := fun x : EuclideanSpace ℝ (Fin d) => ∑ y ∈ P, 1 / (max δ (dist x y)) ^ s
  change ∑ x ∈ P, v x ≤ C * (P.card : ℝ) ^ 2 at h
  let A := P.filter fun x => v x ≤ 2 * C * P.card
  have hA : A ⊆ P := filter_subset _ _
  have hn : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr hP
  have pos (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ v x := by
    unfold v
    exact sum_nonneg fun y _ => (div_pos one_pos
      (Real.rpow_pos_of_pos (hδ.trans_le (le_max_left _ _)) s)).le
  have bad : ((P \ A).card : ℝ) * (2 * C * P.card) ≤ C * (P.card : ℝ) ^ 2 := by
    calc
      _ = ∑ _x ∈ P \ A, 2 * C * (P.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ P \ A, v x := by
        refine sum_le_sum fun x hx => le_of_not_ge fun hle => ?_
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hle⟩)
      _ ≤ ∑ x ∈ P, v x :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => pos x)
      _ ≤ _ := h
  have small : 2 * (P \ A).card ≤ P.card := by
    have aux : 2 * ((P \ A).card : ℝ) ≤ P.card := by
      apply le_of_mul_le_mul_right _ (show 0 < C * P.card by positivity)
      linarith
    exact_mod_cast aux
  rw [card_sdiff_of_subset hA] at small
  have half : P.card ≤ 2 * A.card := by omega
  refine ⟨A, hA, half, ?_⟩
  intro x hx r hr
  have hrp := Real.rpow_pos_of_pos (hδ.trans_le hr) s
  let T := A.filter fun y => dist x y ≤ r
  change (T.card : ℝ) ≤ _
  rw [← div_le_iff₀ hrp]
  calc
    _ = ∑ _y ∈ T, 1 / r ^ s := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ y ∈ T, 1 / (max δ (dist x y)) ^ s := by
      refine sum_le_sum fun y hy => one_div_le_one_div_of_le
        (Real.rpow_pos_of_pos (hδ.trans_le (le_max_left _ _)) s) ?_
      exact Real.rpow_le_rpow (hδ.trans_le (le_max_left _ _)).le
        (max_le hr (mem_filter.mp hy).2) hs
    _ ≤ v x := by
      refine sum_le_sum_of_subset_of_nonneg (Subset.trans (filter_subset _ _) hA) ?_
      exact fun y _ _ => (div_pos one_pos
        (Real.rpow_pos_of_pos (hδ.trans_le (le_max_left _ _)) s)).le
    _ ≤ 2 * C * P.card := (mem_filter.mp hx).2
    _ ≤ 4 * C * A.card := by
      have hc : (P.card : ℝ) ≤ 2 * A.card := by exact_mod_cast half
      nlinarith

theorem same_cell {δ x y : ℝ} {j : ℤ} (hx : x ∈ Set.Ico ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) (hy : y ∈ Set.Ico ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) :
    |x - y| < δ := by
  rcases hx with ⟨hx, hx'⟩
  rcases hy with ⟨hy, hy'⟩
  rw [abs_lt]
  constructor <;> linarith

theorem cell_iff {δ x : ℝ} (hδ : 0 < δ) (j : ℤ) :
    x ∈ Set.Ico ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) ↔ ⌊x / δ⌋ = j := by
  rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  rfl

/-- The collision count controls the number of occupied intervals even when
many pairs have exactly the same length. -/
theorem occupied {ι : Type} (G : Finset ι) (f : ι → ℝ) {δ K : ℝ}
    (hG : G.Nonempty) (hδ : 0 < δ) (hK : 0 < K)
    (hcol : (∑ p ∈ G, ((G.filter fun q => |f q - f p| < δ).card : ℝ)) ≤
      K * δ * (G.card : ℝ) ^ 2) :
    1 / K ≤ ((G.image fun p => ⌊f p / δ⌋).card : ℝ) * δ := by
  let b := fun p => ⌊f p / δ⌋
  let J := G.image b
  let m := fun j => ((G.filter fun p => b p = j).card : ℝ)
  let c := fun p => ((G.filter fun q => |f q - f p| < δ).card : ℝ)
  have maps : ∀ p ∈ G, b p ∈ J := fun p hp => mem_image_of_mem b hp
  have total : ∑ j ∈ J, m j = (G.card : ℝ) := by
    simpa [m] using sum_fiberwise_of_maps_to maps (fun _ => (1 : ℝ))
  have squares : ∑ j ∈ J, (m j) ^ 2 ≤ K * δ * (G.card : ℝ) ^ 2 := by
    refine le_trans ?_ hcol
    change _ ≤ ∑ p ∈ G, c p
    rw [← sum_fiberwise_of_maps_to maps c]
    refine sum_le_sum fun j _ => ?_
    calc
      _ = ∑ _p ∈ G.filter (fun p => b p = j), m j := by
        rw [sum_const, nsmul_eq_mul, sq]
      _ ≤ _ := by
        refine sum_le_sum fun p hp => Nat.cast_le.mpr (card_le_card ?_)
        intro q hq
        refine mem_filter.mpr ⟨(mem_filter.mp hq).1, same_cell
          ((cell_iff hδ j).mpr (mem_filter.mp hq).2)
          ((cell_iff hδ j).mpr (mem_filter.mp hp).2)⟩
  have cs : (G.card : ℝ) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J, (m j) ^ 2 := by
    simpa [total] using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) m
  have hn : 0 < (G.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG
    positivity
  change 1 / K ≤ (J.card : ℝ) * δ
  rw [div_le_iff₀ hK]
  apply le_of_mul_le_mul_right _ hn
  linarith [cs.trans (mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg J.card))]

/-- The intervals form a disjoint measurable subset of any open cover
containing a ball of the sampling radius at each observed length. -/
theorem cover_bound {ι : Type} (G : Finset ι) (f : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {U : Set ℝ} (hU : ∀ p ∈ G, ball (f p) δ ⊆ U) :
    ENNReal.ofReal (((G.image fun p => ⌊f p / δ⌋).card : ℝ) * δ) ≤ volume U := by
  let J := G.image fun p => ⌊f p / δ⌋
  have disj : (↑J : Set ℤ).PairwiseDisjoint
      (fun j => Set.Ico ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      hij (((cell_iff hδ i).mp hi).symm.trans ((cell_iff hδ j).mp hj))
  have sub : (⋃ j ∈ J, Set.Ico ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) ⊆ U := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    apply hU p hp
    rw [mem_ball, Real.dist_eq]
    exact same_cell hx ((cell_iff hδ _).mpr rfl)
  have meas (j : ℤ) : volume (Set.Ico ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) = ENNReal.ofReal δ := by
    rw [Real.volume_Ico]
    congr 1
    ring
  refine le_trans ?_ (measure_mono sub)
  rw [measure_biUnion_finset disj (fun _ _ => measurableSet_Ico)]
  simp only [meas, sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  exact le_rfl

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3.H2 := by
  intro sample estimate d hd S hc hpure hdim
  obtain ⟨s, C, hs, hC, samples⟩ := sample d hd S hc hpure hdim
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨K, hK, bound⟩ := estimate d hd s (4*C) (max R 1) hs (by positivity)
    (lt_max_of_lt_right zero_lt_one)
  have compact : IsCompact (distanceSet S) := by
    have eq : distanceSet S = (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => dist p.1 p.2) '' (S ×ˢ S) := by
      ext r
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
    rw [eq]
    exact (hc.prod hc).image continuous_dist
  intro hzero
  obtain ⟨U, sub, ho, hvol⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) (distanceSet S)
    (ENNReal.ofReal (1 / K)) (by rw [hzero]; exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨ε, he, cover⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => U)
    compact (fun _ => ho) (fun _ hx => Set.mem_iUnion.mpr ⟨(), sub hx⟩)
  obtain ⟨δ, hδ, hδε, P, hP, hPS, energy⟩ := samples (min ε 1) (by positivity)
  obtain ⟨A, hAP, half, growth⟩ := prune hP hδ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hC energy
  have hA : A.Nonempty := by
    have := card_pos.mpr hP
    exact card_pos.mp (by omega)
  have hAS : ∀ x ∈ A, x ∈ S := fun _ hx => hPS (hAP hx)
  obtain ⟨G, hG, hGA, hcol⟩ := bound δ hδ (lt_min_iff.mp hδε).2 A hA
    (fun x hx => (hR x (hAS x hx)).trans (le_max_left _ _)) growth
  apply hvol.not_ge
  refine (ENNReal.ofReal_le_ofReal (occupied G (fun p => dist p.1 p.2) hG hδ hK hcol)).trans
    (cover_bound G (fun p => dist p.1 p.2) hδ ?_)
  intro p hp
  obtain ⟨hx, hy⟩ := mem_product.mp (hGA hp)
  obtain ⟨_, hball⟩ := cover (dist p.1 p.2) ⟨p.1, hAS _ hx, p.2, hAS _ hy, rfl⟩
  exact (ball_subset_ball (lt_min_iff.mp hδε).1.le).trans hball

end OMA.R_wp_falconer_s_conjecture_R3_H2_R1
