import OMAReductions.R_FusibleNumber_conj_7_1_R1

/-!
# Base Interval Split (`n = 0` vs. `1 ≤ n`) with Simplified Fusion Partner for `FusibleNumber.conj_7_1.R1.H2`

Splits the strict-interior preimage fusibility step `FusibleNumber.conj_7_1.R1.H2` cleanly between
the base interval `n = 0` (where `y + 1 - (y - x) / 2 ^ 0 = x + 1` and the fusion partner
simplifies algebraically to `2 * q - 1 - y`) and deeper dyadic subintervals `1 ≤ n`:
- `H1`: base interval `n = 0`, `q ∈ Set.Ioo (x + 1) (y + 1 - (y - x) / 2)`, partner `2 * q - 1 - y`;
- `H2`: deeper dyadic subintervals `1 ≤ n`.
-/

namespace OMA.R_FusibleNumber_conj_7_1_R1_H2_R1

/-- Base interval `n = 0` with algebraically simplified left endpoint `x + 1` and fusion partner
`2 * q - 1 - y`. -/
def H1 : Prop :=
  ∀ (x y q : ℚ), 0 < x → x < y →
    FusibleNumber.IsFusible x →
    FusibleNumber.IsFusible y →
    (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →
    FusibleNumber.IsFusible q →
    q ∈ Set.Ioo (x + 1) (y + 1 - (y - x) / 2) →
    FusibleNumber.IsFusible (2 * q - 1 - y)

/-- Deeper dyadic subintervals `1 ≤ n`. -/
def H2 : Prop :=
  ∀ (x y q : ℚ) (n : ℕ), 1 ≤ n → 0 < x → x < y →
    FusibleNumber.IsFusible x →
    FusibleNumber.IsFusible y →
    (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →
    FusibleNumber.IsFusible q →
    q ∈ Set.Ioo (y + 1 - (y - x) / 2 ^ n) (y + 1 - (y - x) / 2 ^ (n + 1)) →
    FusibleNumber.IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * (y - x))

theorem main : H1 → H2 → OMA.R_FusibleNumber_conj_7_1_R1.H2 := by
  intro h0 hpos x y q n hx hlt hfx hfy hgap hfq hqmem
  by_cases hn0 : n = 0
  · subst hn0
    have hq' : q ∈ Set.Ioo (x + 1) (y + 1 - (y - x) / 2) := by
      have hL : y + 1 - (y - x) / (2 : ℚ) ^ 0 = x + 1 := by ring
      have hR : y + 1 - (y - x) / (2 : ℚ) ^ (0 + 1) = y + 1 - (y - x) / 2 := by ring
      rwa [hL, hR] at hqmem
    have hpartner : 2 * q - 1 - x - (2 - 1 / (2 : ℚ) ^ 0) * (y - x) = 2 * q - 1 - y := by ring
    rw [hpartner]
    exact h0 x y q hx hlt hfx hfy hgap hfq hq'
  · exact hpos x y q n (by omega) hx hlt hfx hfy hgap hfq hqmem

end OMA.R_FusibleNumber_conj_7_1_R1_H2_R1
