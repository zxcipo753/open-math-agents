import OMAStatements.S_arxiv_2509_12902

/-!
# Sampling at square cutoffs

Local finiteness makes the double-coset count monotone. Each spectral
power has slope bounded by one above one, so the gap between consecutive
squares costs at most a constant times the square root of the cutoff.
-/

namespace OMA.R_arxiv_2509_12902_R1

open OMA.S_arxiv_2509_12902

/-- Local finiteness of the double cosets below a fixed cutoff. -/
def H1 : Prop :=
  ∀ (Γ : Subgroup SLTwo) (H : Subgroup ↥Γ) (L : ℝ),
    IsSurfaceGroup Γ → IsGeodesicStabilizer Γ H L → ∀ X : ℝ, 1 ≤ X →
    Finite {q : DoubleCoset.Quotient (H : Set ↥Γ) (H : Set ↥Γ) //
      ∃ g ∈ DoubleCoset.quotToDoubleCoset H H q, arcInvariant g.val < X}

/-- Spectral estimate only on the sequence of integer squares. -/
def H2 : Prop :=
  ∀ (Γ : Subgroup SLTwo) (H : Subgroup ↥Γ) (L : ℝ) (D : Set Plane),
    IsSurfaceGroup Γ → IsGeodesicStabilizer Γ H L → IsFundamentalDomain Γ D →
    ∀ (k : ℕ) (s : Fin k → ℝ) (u : Fin k → Plane → ℝ),
      IsSmallSpectralBasis Γ D s u →
      ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n : ℕ, N ≤ n →
          |(arcCount H ((n : ℝ) ^ 2) : ℝ) - spectralMainTerm L ((n : ℝ) ^ 2) s u| ≤
            C * Real.rpow ((n : ℝ) ^ 2) (1 / 2 + ε)

lemma countMono (finite : H1) {Γ : Subgroup SLTwo} {H : Subgroup ↥Γ} {L : ℝ}
    (hg : IsSurfaceGroup Γ) (hh : IsGeodesicStabilizer Γ H L)
    {x y : ℝ} (hy : 1 ≤ y) (hxy : x ≤ y) : (arcCount H x : ℝ) ≤ arcCount H y := by
  let := finite Γ H L hg hh y hy
  apply Nat.cast_le.mpr
  unfold arcCount
  refine Nat.card_le_card_of_injective (fun q => ⟨q.val, ?_⟩) ?_
  · obtain ⟨g, h, h'⟩ := q.property
    exact ⟨g, h, h'.trans_le hxy⟩
  · intro a b he
    have e := congrArg Subtype.val he
    exact Subtype.ext e

lemma powerGap {x y s : ℝ} (hx : 1 ≤ x) (h : x ≤ y) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |y ^ s - x ^ s| ≤ y - x := by
  have px : 0 < x := by linarith
  have py := px.trans_le h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow px.le h hs))]
  have ratio := Real.rpow_le_rpow_of_nonpos px h (sub_nonpos.mpr hs')
  rw [Real.rpow_sub_one py.ne', Real.rpow_sub_one px.ne', div_le_div_iff₀ py px] at ratio
  have bound := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hx hs')
    (sub_nonneg.mpr h)
  apply le_of_mul_le_mul_right _ px
  nlinarith only [ratio, bound]

lemma variation {k : ℕ} (s : Fin k → ℝ) (w : Fin k → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    |(∑ i, w i * y ^ s i) - ∑ i, w i * x ^ s i| ≤ (∑ i, |w i|) * (y - x) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (powerGap hx h (hs i).1 (hs i).2) (abs_nonneg _)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_12902.main := by
  intro finite sample Γ H L D hg hh hd k s u basis ε hε
  obtain ⟨C, N, hc, grid⟩ := sample Γ H L D hg hh hd k s u basis ε hε
  let e : ℝ := 1 / 2 + ε
  have he : 0 < e := by unfold e; positivity
  let w := fun j => 2 / Real.pi * gammaFactor (s j) * (geodesicPeriod L (u j)) ^ 2
  let W := ∑ i, |w i|
  have hw : 0 ≤ W := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs (i) : 0 ≤ s i ∧ s i ≤ 1 :=
    ⟨by linarith [(basis.1 i).1], (basis.1 i).2.1⟩
  refine ⟨C * (4 : ℝ) ^ e + 3 * W, ((N : ℝ) + 1) ^ 2, by positivity, ?_, ?_⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) N]
  intro X hX
  have one : 1 ≤ X := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have px : 0 ≤ X := by linarith
  let n := ⌊Real.sqrt X⌋₊
  have low : (n : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
  have high : Real.sqrt X < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have sq := Real.sq_sqrt px
  have start : (N : ℝ) + 1 ≤ Real.sqrt X := by nlinarith [Real.sqrt_nonneg X]
  have hn : N ≤ n := by exact_mod_cast (show (N : ℝ) ≤ n by linarith)
  have npos : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from Nat.le_floor (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]))
  let a := (n : ℝ) ^ 2
  let b := ((n : ℝ) + 1) ^ 2
  have ha : 1 ≤ a := by unfold a; nlinarith
  have left : a ≤ X := by unfold a; nlinarith
  have right : X ≤ b := by unfold b; nlinarith [Real.sqrt_nonneg X]
  have upper : b ≤ 4 * X := by unfold b; unfold a at left; nlinarith
  have gap : b - a ≤ 3 * X ^ e := by
    have hroot : Real.sqrt X ≤ X ^ e := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le one (by unfold e; linarith)
    unfold a b
    linarith
  have endpoint (m : ℕ) (hm : N ≤ m) (bound : (m : ℝ) ^ 2 ≤ b) :
      |(arcCount H ((m : ℝ) ^ 2) : ℝ) - spectralMainTerm L ((m : ℝ) ^ 2) s u| ≤
        C * (4 : ℝ) ^ e * X ^ e := by
    refine (grid m hm).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) px]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) (bound.trans upper) he.le) hc.le
  have lo := (abs_le.mp (endpoint n hn (left.trans right))).1
  have hi := (abs_le.mp (endpoint (n + 1) (by omega) (by push_cast; exact le_rfl))).2
  rw [Nat.cast_add, Nat.cast_one] at hi
  have diff (x y : ℝ) (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
      spectralMainTerm L y s u - spectralMainTerm L x s u ≤ 3 * W * X ^ e := by
    refine (le_abs_self _).trans ((variation s w hs (ha.trans ax) xy).trans ?_)
    have bound := mul_le_mul_of_nonneg_left (show y - x ≤ 3 * X ^ e by linarith) hw
    linarith
  have ml := countMono finite hg hh one left
  have mr := countMono finite hg hh (one.trans right) right
  change -(C * (4 : ℝ) ^ e * X ^ e) ≤ (arcCount H a : ℝ) - spectralMainTerm L a s u at lo
  change (arcCount H b : ℝ) - spectralMainTerm L b s u ≤ C * (4 : ℝ) ^ e * X ^ e at hi
  change |_ - _| ≤ _ * X ^ e
  exact abs_le.mpr ⟨by linarith only [lo, ml, diff a X le_rfl left right],
    by linarith only [hi, mr, diff X b left right le_rfl]⟩

end OMA.R_arxiv_2509_12902_R1
