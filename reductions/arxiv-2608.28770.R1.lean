import OMAStatements.S_arxiv_2608_28770

/-!
# Flat intervals as obstructions to power decay

A positive power bound on the mass in thin strips would bound the
horizontal width of each nearly affine interval. Choosing the order of
flatness after the strip exponent makes that bound quadratic in the
width. The construction hypothesis involves no oscillatory integrals.
-/

namespace OMA.R_arxiv_2608_28770_R1

open OMA.S_arxiv_2608_28770 MeasureTheory Set
open scoped Pointwise ENNReal NNReal

/-- A graph with the sumset property and arbitrarily flat pieces on every subarc. -/
def H1 : Prop :=
  ∃ (a b : ℝ) (f : ℝ → ℝ), a < b ∧ StrictConvexOn ℝ (Icc a b) f ∧
    (∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)) ∧
    (∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E → 1 < dimH E →
      0 < volume (E + graphOver f (Icc a b))) ∧
    ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ u v s t : ℝ, c ≤ u ∧ u < v ∧ v ≤ d ∧ v - u < δ ∧
        ∀ x ∈ Icc u v, |f x - (s * x + t)| ≤ (v - u) ^ m

/-- Power decay forces a uniform strip estimate on horizontal lengths. -/
def H2 : Prop :=
  ∀ (f : ℝ → ℝ) (c d : ℝ), c < d →
    (∃ K : ℝ≥0, LipschitzOnWith K f (Icc c d)) →
    ∀ α C R : ℝ, 0 < α →
    (∀ ξ : EuclideanSpace ℝ (Fin 2), R ≤ ‖ξ‖ →
      ‖ξ‖ ^ α * ‖arclengthFT (graphOver f (Icc c d)) ξ‖ ≤ C) →
    ∃ β B : ℝ, 0 < β ∧ 0 < B ∧
      ∀ u v s t ε : ℝ, c ≤ u → u < v → v ≤ d → 0 < ε → ε ≤ 1 →
        (∀ x ∈ Icc u v, |f x - (s * x + t)| ≤ ε) → v - u ≤ B * ε ^ β

/-- Below dimension one there are compact tests whose sum with the graph is null. -/
def H3 : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b →
    (∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)) →
    ∀ t : ℝ≥0∞, t < 1 → ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact E ∧ t < dimH E ∧ volume (E + graphOver f (Icc a b)) = 0

lemma flatScale {β B : ℝ} (hb : 0 < β) (hB : 0 < B) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w < δ →
      w ^ m ≤ 1 ∧ B * (w ^ m) ^ β < w := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / β)
  refine ⟨m, min 1 (1 / B), by positivity, ?_⟩
  intro w hw small
  obtain ⟨h1, h2⟩ := lt_min_iff.mp small
  refine ⟨pow_le_one₀ hw.le h1.le, ?_⟩
  have e := (div_lt_iff₀ hb).mp hm
  have h := Real.rpow_le_rpow_of_exponent_ge hw h1.le e.le
  rw [Real.rpow_two] at h
  rw [← Real.rpow_natCast_mul hw.le]
  calc
    _ ≤ B * w ^ 2 := mul_le_mul_of_nonneg_left h hB.le
    _ = w * B * w := by ring
    _ < w := by simpa using mul_lt_mul_of_pos_right ((lt_div_iff₀ hB).mp h2) hw

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2608_28770.main := by
  rintro ⟨a, b, f, hab, convex, lip, upper, flat⟩ strips tests
  refine ⟨a, b, f, hab, convex, lip, le_antisymm (sInf_le upper) ?_, ?_⟩
  · apply le_sInf
    intro t ht
    by_contra! low
    obtain ⟨E, compact, dim, null⟩ := tests f a b hab lip t low
    exact (ht E compact dim).ne' null
  intro c d hac hcd hdb α ha C R
  by_contra! decay
  obtain ⟨K, hK⟩ := lip
  obtain ⟨β, B, hb, hB, bound⟩ :=
    strips f c d hcd ⟨K, hK.mono (Icc_subset_Icc hac hdb)⟩ α C R ha decay
  obtain ⟨m, δ, hd, scale⟩ := flatScale hb hB
  obtain ⟨u, v, s, t, hu, huv, hv, small, approx⟩ := flat c d hac hcd hdb m δ hd
  have w := sub_pos.mpr huv
  obtain ⟨one, strict⟩ := scale (v - u) w small
  exact strict.not_ge (bound u v s t _ hu huv hv (pow_pos w m) one approx)

end OMA.R_arxiv_2608_28770_R1
