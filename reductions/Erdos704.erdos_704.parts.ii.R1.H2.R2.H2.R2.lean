import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R2

/-!
# Finite obstructions for unit-distance colorings of a fixed cube

The first input asks how large a finite subgraph is needed to detect the
chromatic number up to a subexponential factor. The second concerns only
independent sets. In contrapositive form, a finite set in high dimension
with small independence ratio must have a counterpart in a prescribed
smaller dimension, with a small loss in the logarithmic rate.

Greedy deletion links the two inputs. A lower bound p on the independence
ratio of every subset gives a k-coloring whenever the initial size is
strictly less than exp(k p). This is why a doubly exponential size cutoff
suffices. No bound on the dimension at which transfer starts is required.
-/

namespace OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2_H2_R2

open Erdos704 Filter
open scoped Topology Classical

private theorem greedy {V : Type} (G : SimpleGraph V) {p : ℝ}
    (k : ℕ) (S : Finset V)
    (pick : ∀ T ⊆ S, ∃ I ⊆ T, (T.card : ℝ) * p ≤ I.card ∧
      ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (small : (S.card : ℝ) < Real.exp (k * p)) :
    (G.induce (S : Set V)).Colorable k := by
  induction k generalizing S with
  | zero =>
    have h : S.card < 1 := by
      exact_mod_cast (show (S.card : ℝ) < 1 by simpa using small)
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨SimpleGraph.Coloring.mk (fun x => False.elim (by
      have hx : x.val ∈ S := x.property
      simp [he] at hx)) (by
        intro x y _
        have hx : x.val ∈ S := x.property
        simp [he] at hx)⟩
  | succ k ih =>
    obtain ⟨I, hi, hcard, hind⟩ := pick S (Finset.Subset.refl _)
    have rem : ((S \ I).card : ℝ) < Real.exp (k * p) := by
      have sum : ((S \ I).card : ℝ) + I.card = S.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hi
      calc
        _ ≤ (S.card : ℝ) * (-p + 1) := by nlinarith
        _ ≤ (S.card : ℝ) * Real.exp (-p) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
        _ < Real.exp ((↑(k + 1) : ℝ) * p) * Real.exp (-p) :=
          mul_lt_mul_of_pos_right small (Real.exp_pos _)
        _ = _ := by rw [← Real.exp_add]; push_cast; ring_nf
    obtain ⟨c⟩ := ih (S \ I)
      (fun T ht => pick T (ht.trans Finset.sdiff_subset)) rem
    let color : ↥(S : Set V) → Fin (k + 1) := fun x =>
      if hx : x.val ∈ I then 0
      else (c ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).succ
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro x y hxy
    change G.Adj x.val y.val at hxy
    by_cases hx : x.val ∈ I <;> by_cases hy : y.val ∈ I
    · exact (hind _ hx _ hy hxy).elim
    · simp only [color, dif_pos hx, dif_neg hy]
      exact (Fin.succ_ne_zero _).symm
    · simp only [color, dif_neg hx, dif_pos hy]
      exact Fin.succ_ne_zero _
    · simp only [color, dif_neg hx, dif_neg hy, ne_eq, Fin.succ_inj]
      exact c.valid hxy

private abbrev Box (r n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 ≤ x i ∧ x i < (r : ℝ)}

private abbrev graph (r n : ℕ) := (unitDistanceGraph n).induce (Box r n)

private noncomputable def rate (r n : ℕ) : ℝ :=
  Real.log ((graph r n).chromaticNumber.toNat : ℝ) / n

private lemma box_color (r n : ℕ) (hr : 0 < r) :
    0 < (graph r n).chromaticNumber.toNat ∧
    (graph r n).Colorable (graph r n).chromaticNumber.toNat := by
  have : Nonempty (Box r n) := ⟨⟨0, fun _ => by
    change (0 : ℝ) ≤ 0 ∧ 0 < (r : ℝ)
    exact ⟨le_rfl, by exact_mod_cast hr⟩⟩⟩
  obtain ⟨k, hk⟩ := OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.cube_finite n r
  have hc : (graph r n).Colorable k := hk
  exact ⟨ENat.toNat_pos (ne_of_gt hc.chromaticNumber_pos)
    (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨k, hc⟩),
    SimpleGraph.colorable_chromaticNumber hc⟩

private lemma rate_nonneg {r : ℕ} (hr : 0 < r) (n : ℕ) : 0 ≤ rate r n := by
  have h : 1 ≤ (graph r n).chromaticNumber.toNat := (box_color r n hr).1
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by positivity)

private lemma extract {V : Type} {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k)
    (S : Finset V) :
    ∃ I ⊆ S, S.card ≤ k * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  obtain ⟨c⟩ := hc
  by_cases hs : S.Nonempty
  · obtain ⟨x, _⟩ := hs
    let f (i : Fin k) := S.filter (fun y => c y = i)
    obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => (f j).card)
      ⟨c x, Finset.mem_univ _⟩
    refine ⟨f i, Finset.filter_subset _ _, ?_, ?_⟩
    · have sub : S ⊆ Finset.univ.biUnion f := fun y hy =>
        Finset.mem_biUnion.mpr ⟨c y, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
      calc
        _ ≤ (Finset.univ.biUnion f).card := Finset.card_le_card sub
        _ ≤ ∑ j, (f j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin k, (f i).card := Finset.sum_le_sum hm
        _ = _ := by simp
    · intro y hy z hz h
      exact c.valid h ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hz).2.symm)
  · exact ⟨∅, Finset.empty_subset _, by simp [Finset.not_nonempty_iff_eq_empty.mp hs], by simp⟩

/-- A finite witness for the box chromatic number, allowing exponential slack
with arbitrarily small exponent. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let B := {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i < (r : ℝ)}
    let G := (unitDistanceGraph n).induce B
    ∃ S : Finset B, (S.card : ℝ) < Real.exp (Real.exp (δ * n)) ∧
      ∀ k : ℕ, (G.induce (S : Set B)).Colorable k →
        (G.chromaticNumber.toNat : ℝ) ≤ Real.exp (δ * n) * k

/-- Transfer of an independence ratio bound. Only sets below the witness
size cutoff need be considered in the higher dimension. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    ∀ a : ℝ, 0 ≤ a →
    (∀ T : Finset {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ x i ∧ x i < (r : ℝ)},
      ∃ I ⊆ T, (T.card : ℝ) * Real.exp (-(a * m)) ≤ I.card ∧
        ∀ x ∈ I, ∀ y ∈ I, dist x.val y.val ≠ 1) →
    ∀ᶠ n : ℕ in atTop,
      ∀ T : Finset {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i ∧ x i < (r : ℝ)},
        (T.card : ℝ) < Real.exp (Real.exp (δ * n)) →
        ∃ I ⊆ T, (T.card : ℝ) * Real.exp (-((a + δ) * n)) ≤ I.card ∧
          ∀ x ∈ I, ∀ y ∈ I, dist x.val y.val ≠ 1

section Estimates

private lemma finite_ratio {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (T : Finset (Box r m)) :
    ∃ I ⊆ T, (T.card : ℝ) * Real.exp (-(rate r m * m)) ≤ I.card ∧
      ∀ x ∈ I, ∀ y ∈ I, dist x.val y.val ≠ 1 := by
  obtain ⟨hk, hc⟩ := box_color r m hr
  obtain ⟨I, hi, hcard, hind⟩ := extract hc T
  refine ⟨I, hi, ?_, hind⟩
  have hp : (0 : ℝ) < (graph r m).chromaticNumber.toNat := by exact_mod_cast hk
  rw [rate, div_mul_cancel₀ _ (by positivity), Real.exp_neg, Real.exp_log hp,
    ← div_eq_mul_inv, div_le_iff₀ hp, mul_comm (I.card : ℝ)]
  exact_mod_cast hcard

private lemma rounding {a δ : ℝ} {n : ℕ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hn : 1 ≤ δ * (n : ℝ)) :
    ∃ k : ℕ, Real.exp (δ * n) ≤ (k : ℝ) * Real.exp (-((a + δ) * n)) ∧
      Real.exp (δ * n) * k ≤ Real.exp ((a + 4 * δ) * n) := by
  let u := Real.exp ((a + 2 * δ) * n)
  have hu : 1 ≤ u := Real.one_le_exp_iff.mpr (by positivity)
  have hd : 2 ≤ Real.exp (δ * n) := by linarith [Real.add_one_le_exp (δ * n)]
  refine ⟨⌈u⌉₊, ?_, ?_⟩
  · calc
      _ = u * Real.exp (-((a + δ) * n)) := by
        dsimp [u]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.exp_pos _).le
  · have hk : (↑⌈u⌉₊ : ℝ) ≤ Real.exp (δ * n) * u := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ u by linarith)
      nlinarith
    calc
      _ ≤ Real.exp (δ * n) * (Real.exp (δ * n) * u) :=
        mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = _ := by dsimp [u]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem compare_rates (h₁ : H1) (h₂ : H2) {r : ℕ} (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, rate r n ≤ rate r m + 4 * δ := by
  filter_upwards [h₂ r hr δ hδ, eventually_ge_atTop 1] with m htrans hm
  have ha := rate_nonneg hr m
  have ht := htrans (rate r m) ha (finite_ratio hr hm)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [ht, h₁ r hr δ hδ, eventually_ge_atTop N, eventually_ge_atTop 1]
    with n hlarge hw hn hn'
  have hd : 1 ≤ δ * (n : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact hN.le.trans (Nat.cast_le.mpr hn)
  obtain ⟨k, hlow, hupp⟩ := rounding ha hδ hd
  obtain ⟨S, hs, hbound⟩ := hw
  have hc : ((graph r n).induce (S : Set (Box r n))).Colorable k := by
    apply greedy _ (p := Real.exp (-((rate r m + δ) * n))) k S
    · intro T hT
      exact hlarge T (lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hT)) hs)
    · exact hs.trans_le (Real.exp_le_exp.mpr hlow)
  have hp : (0 : ℝ) < (graph r n).chromaticNumber.toNat := by
    exact_mod_cast (box_color r n hr).1
  exact (div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn')).mpr
    ((Real.log_le_iff_le_exp hp).mpr ((hbound k hc).trans hupp))

/-- Approximate one-sided comparison with each late term forces convergence.
The two eventual quantifiers need not have a common threshold. -/
private lemma convergence (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (cmp : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, f n ≤ f m + 4 * δ) :
    ∃ a : ℝ, Tendsto f atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (cmp (ε / 8) (by positivity))
  let tail := f '' Set.Ici M
  have hne : tail.Nonempty := ⟨f M, M, (show M ≤ M from le_rfl), rfl⟩
  have hb : BddBelow tail := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, _, rfl⟩
    exact hf j
  obtain ⟨_, ⟨j, hj, rfl⟩, hv⟩ :=
    exists_lt_of_csInf_lt hne (show sInf tail < sInf tail + ε / 2 by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hM j hj)
  have interval (k : ℕ) (hk : max M N ≤ k) :
      sInf tail ≤ f k ∧ f k < sInf tail + ε := by
    obtain ⟨hm, hn⟩ := max_le_iff.mp hk
    exact ⟨csInf_le hb ⟨k, hm, rfl⟩, by linarith [hN k hn]⟩
  refine ⟨max M N, ?_⟩
  intro m hm n hn
  obtain ⟨hl, hu⟩ := interval m hm
  obtain ⟨hl', hu'⟩ := interval n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Estimates

theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2.H2 := by
  intro h₁ h₂ R
  have hr : 0 < R + 1 := Nat.succ_pos _
  exact ⟨R + 1, Nat.le_succ _, convergence (rate (R + 1)) (rate_nonneg hr)
    (fun _ hδ => compare_rates h₁ h₂ hr hδ)⟩

end OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2_H2_R2
