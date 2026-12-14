import OMAReductions.R_arxiv_2308_03925_R1

/-! Local volume accounting with a fixed buffer around a finite packing.
The buffer is chosen before extracting the window. -/

namespace OMA.R_arxiv_2308_03925_R1_H2_R1

open MeasureTheory OMA.S_arxiv_2308_03925

/-- A finite window approximates the upper density even when its volume is
charged for an extra margin of width R on every face. -/
def H1 : Prop :=
  ∀ (Y : Set Ambient) (T : ℝ), 0 < T →
    (∀ y ∈ Y, ∀ i : Fin 48,
      y + T • EuclideanSpace.single i (1 : ℝ) ∈ Y ∧
      y - T • EuclideanSpace.single i (1 : ℝ) ∈ Y) →
    Y.Pairwise (fun x y => Real.sqrt 6 ≤ dist x y) →
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ (t : ℝ) (S : Finset Ambient),
      0 < t ∧ (S : Set Ambient) ⊆ Y ∧ (∀ x ∈ S, ∀ i, |x i| ≤ t / 2) ∧
      (packingDensity Y (Real.sqrt 6 / 2) - ε) * (t + 2 * R) ^ 48 ≤
        S.card * volume.real (Metric.closedBall (0 : Ambient) (Real.sqrt 6 / 2))

/-- A local certificate on finite configurations. Truncate each nearest-site
cell at a common radius. A site can receive credit only from overlapping
truncation balls, and each credit is debited at the other endpoint. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
    ∀ S : Finset Ambient, (S : Set Ambient).Pairwise (fun x y => Real.sqrt 6 ≤ dist x y) →
      ∃ w : Ambient → Ambient → ℝ,
        (∀ x ∈ S, ∀ y ∈ S, w x y = -w y x) ∧
        (∀ x ∈ S, ∀ y ∈ S, 2 * R < dist x y → w x y = 0) ∧
        ∀ x ∈ S, (1 : ℝ) ≤ (1 + δ) * volume.real (Metric.closedBall x R ∩
          {z | ∀ y ∈ S, dist z x ≤ dist z y}) + ∑ y ∈ S, w x y

/-- Truncated nearest-site cells have disjoint interiors and fit in the
enlarged cube. The bisector ties must be treated as null sets. -/
def H3 : Prop :=
  ∀ (R t : ℝ), 0 < R → 0 < t → ∀ S : Finset Ambient,
    (∀ x ∈ S, ∀ i, |x i| ≤ t / 2) →
    (∑ x ∈ S, volume.real (Metric.closedBall x R ∩
      {z | ∀ y ∈ S, dist z x ≤ dist z y})) ≤ (t + 2 * R) ^ 48

lemma cancel (S : Finset Ambient) (w : Ambient → Ambient → ℝ)
    (hw : ∀ x ∈ S, ∀ y ∈ S, w x y = -w y x) :
    (∑ x ∈ S, ∑ y ∈ S, w x y) = 0 := by
  have eq : (∑ x ∈ S, ∑ y ∈ S, w x y) = -(∑ x ∈ S, ∑ y ∈ S, w x y) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hw x hx y hy
  linarith

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2308_03925_R1.H2 := by
  intro window localBound cells Y T ht periodic sep
  let b := volume.real (Metric.closedBall (0 : Ambient) (Real.sqrt 6 / 2))
  let d := packingDensity Y (Real.sqrt 6 / 2)
  have hb : 0 ≤ b := measureReal_nonneg
  change d ≤ b
  by_contra! bad
  let ε := (d - b) / 3
  have he : 0 < ε := by dsimp [ε]; linarith
  let δ := ε / (b + 1)
  have hd : 0 < δ := div_pos he (by linarith)
  obtain ⟨R, hr, cert⟩ := localBound δ hd
  obtain ⟨t, S, hpos, sub, box, lower⟩ := window Y T ht periodic sep R ε hr he
  obtain ⟨w, skew, _, budget⟩ := cert S (sep.mono sub)
  have summed := Finset.sum_le_sum budget
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
    cancel S w skew, add_zero, ← Finset.mul_sum] at summed
  have size := summed.trans (mul_le_mul_of_nonneg_left (cells R t hr hpos S box) (by positivity))
  have upper : d - ε ≤ (1 + δ) * b := by
    apply le_of_mul_le_mul_right _ (show 0 < (t + 2 * R) ^ 48 by positivity)
    exact lower.trans ((mul_le_mul_of_nonneg_right size hb).trans_eq (by ring))
  have eq : δ * (b + 1) = ε := div_mul_cancel₀ ε (by linarith)
  dsimp [ε] at upper eq
  linarith

end OMA.R_arxiv_2308_03925_R1_H2_R1
