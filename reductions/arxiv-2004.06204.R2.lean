import OMAStatements.S_arxiv_2004_06204
import Mathlib

/-!
# Boundedness Proof and Liminf-Limsup Split of Parity Density (arxiv-2004.06204)

Unconditionally proves that the partial density `(((range N).filter (fun m => Odd (a (8 * m + 7)))).card : ℝ) / N`
lies in `[0, 1]` for all `N`, and splits convergence to `1 / 2` into `1 / 2 ≤ liminf` and `limsup ≤ 1 / 2`.
-/

namespace OMA.R_arxiv_2004_06204_R2

open Filter OMA.S_arxiv_2004_06204

/-- Lower asymptotic density bound `1 / 2 ≤ liminf`. -/
def H1 : Prop :=
  (1 / 2 : ℝ) ≤ liminf
    (fun N : ℕ => (((Finset.range N).filter (fun m => Odd (a (8 * m + 7)))).card : ℝ) / (N : ℝ))
    atTop

/-- Upper asymptotic density bound `limsup ≤ 1 / 2`. -/
def H2 : Prop :=
  limsup
    (fun N : ℕ => (((Finset.range N).filter (fun m => Odd (a (8 * m + 7)))).card : ℝ) / (N : ℝ))
    atTop ≤ (1 / 2 : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_06204.main := by
  intro h1 h2
  let g : ℕ → ℝ := fun N =>
    (((Finset.range N).filter (fun m => Odd (a (8 * m + 7)))).card : ℝ) / (N : ℝ)
  have h01 : ∀ N : ℕ, 0 ≤ g N ∧ g N ≤ 1 := by
    intro N
    dsimp only [g]
    constructor
    · positivity
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        rw [div_le_one hpos]
        have hle : ((Finset.range N).filter (fun m => Odd (a (8 * m + 7)))).card ≤ N := by
          calc ((Finset.range N).filter (fun m => Odd (a (8 * m + 7)))).card
              ≤ (Finset.range N).card := Finset.card_filter_le _ _
            _ = N := Finset.card_range N
        exact_mod_cast hle
  have hbdd_up : atTop.IsBoundedUnder (· ≤ ·) g :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun N => (h01 N).2))⟩
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) g :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun N => (h01 N).1))⟩
  exact tendsto_of_le_liminf_of_limsup_le h1 h2 hbdd_up hbdd_lo

end OMA.R_arxiv_2004_06204_R2
