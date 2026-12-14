import OMAStatements.S_wp_first_move_advantage_in_chess

/-!
# White Non-Loss vs. Black Non-Loss Decomposition for `wp-first-move-advantage-in-chess`

Separates the chess draw-value conjecture cleanly into its two independent strategic obligations:
- `H1`: White guarantees not losing from the initial position (`o ≠ .blackWins`);
- `H2`: Black guarantees not losing from the initial position (`o ≠ .whiteWins`).
-/

namespace OMA.R_wp_first_move_advantage_in_chess_R2

open OMA.S_wp_first_move_advantage_in_chess

/-- White has a strategy from the initial position guaranteeing at least a draw. -/
def H1 : Prop :=
  Guarantees .white (fun o => o ≠ .blackWins) initial

/-- Black has a strategy from the initial position guaranteeing at least a draw. -/
def H2 : Prop :=
  Guarantees .black (fun o => o ≠ .whiteWins) initial

theorem main : H1 → H2 → type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_wp_first_move_advantage_in_chess_R2
