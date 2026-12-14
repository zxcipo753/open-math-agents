import OMAStatements.S_opg_a_game_on_an_n_x_n_grid
import Mathlib

/-!
# Winning-Strategy and Small-Board-Defense Split (opg-a-game-on-an-n-x-n-grid)

Decomposes `IsLeast {n | 0 < n ∧ FirstForcesWin n true ∅ ∅} 5` into the first-player
winning strategy on the `5 × 5` grid (`H1`) and the second-player defense preventing a
first-player forced win on grids of size `1 ≤ n ≤ 4` (`H2`).
-/

namespace OMA.R_opg_a_game_on_an_n_x_n_grid_R2

open OMA.S_opg_a_game_on_an_n_x_n_grid

/-- First player forces a win on the `5 × 5` grid. -/
def H1 : Prop :=
  FirstForcesWin 5 true ∅ ∅

/-- First player cannot force a win on any positive grid of size at most `4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ¬ FirstForcesWin n true ∅ ∅

theorem main : H1 → H2 → type_of% @OMA.S_opg_a_game_on_an_n_x_n_grid.main := by
  intro h1 h2
  refine ⟨⟨by decide, h1⟩, fun n ⟨hn0, hwin⟩ => ?_⟩
  by_contra hlt
  exact h2 n hn0 (by omega) hwin

end OMA.R_opg_a_game_on_an_n_x_n_grid_R2
