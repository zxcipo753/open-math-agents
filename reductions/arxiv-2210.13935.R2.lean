import OMAStatements.S_arxiv_2210_13935
import Mathlib

/-!
# Boundary-Conversion and Growth-Rate Regime Split for Pulled Wave Speeds (arxiv-2210.13935)

Splits the finite-density pulled-speed conjecture into boundary conversion parameters
(`c = 0` or `c = 1`), interior conversion with moderate intrinsic growth (`0 < r ≤ 1`),
and interior conversion with rapid intrinsic growth (`1 < r`).
-/

namespace OMA.R_arxiv_2210_13935_R2

open OMA.S_arxiv_2210_13935

/-- Boundary conversion parameters `c = 0` or `c = 1`. -/
def H1 : Prop :=
  ∀ (timing : Timing) (c s h : ℝ),
    (c = 0 ∨ c = 1) →
    0 < s → s < 1 →
    0 ≤ h → h ≤ 1 →
    0 < linearGrowth timing c s h →
    IsLeast (InfWaveSpeeds timing c s h) (pulledSpeed timing c s h) →
    IsLeast (DensityWaveSpeeds timing 0 c s h) (pulledSpeed timing c s h) →
    ∀ r : ℝ, 0 < r →
      IsLeast (DensityWaveSpeeds timing r c s h) (pulledSpeed timing c s h)

/-- Interior conversion `0 < c < 1` with moderate growth rate `0 < r ≤ 1`. -/
def H2 : Prop :=
  ∀ (timing : Timing) (c s h : ℝ),
    0 < c → c < 1 →
    0 < s → s < 1 →
    0 ≤ h → h ≤ 1 →
    0 < linearGrowth timing c s h →
    IsLeast (InfWaveSpeeds timing c s h) (pulledSpeed timing c s h) →
    IsLeast (DensityWaveSpeeds timing 0 c s h) (pulledSpeed timing c s h) →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      IsLeast (DensityWaveSpeeds timing r c s h) (pulledSpeed timing c s h)

/-- Interior conversion `0 < c < 1` with rapid growth rate `1 < r`. -/
def H3 : Prop :=
  ∀ (timing : Timing) (c s h : ℝ),
    0 < c → c < 1 →
    0 < s → s < 1 →
    0 ≤ h → h ≤ 1 →
    0 < linearGrowth timing c s h →
    IsLeast (InfWaveSpeeds timing c s h) (pulledSpeed timing c s h) →
    IsLeast (DensityWaveSpeeds timing 0 c s h) (pulledSpeed timing c s h) →
    ∀ r : ℝ, 1 < r →
      IsLeast (DensityWaveSpeeds timing r c s h) (pulledSpeed timing c s h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2210_13935.main := by
  intro h1 h2 h3 timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hlin hinf hd0 r hr
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · exact h1 timing 0 s h (Or.inl rfl) hs0 hs1 hh0 hh1 hlin hinf hd0 r hr
  · rcases eq_or_lt_of_le hc1 with rfl | hclt1
    · exact h1 timing 1 s h (Or.inr rfl) hs0 hs1 hh0 hh1 hlin hinf hd0 r hr
    · rcases le_or_gt r 1 with hrle | hrgt
      · exact h2 timing c s h hcpos hclt1 hs0 hs1 hh0 hh1 hlin hinf hd0 r hr hrle
      · exact h3 timing c s h hcpos hclt1 hs0 hs1 hh0 hh1 hlin hinf hd0 r hrgt

end OMA.R_arxiv_2210_13935_R2
