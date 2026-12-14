import OMAReductions.R_wp_vertex_coloring_game_R1_H2_R2

/-!
# Unconditional `5 ≤ n` Lower Bound and Color-Count Threshold Split (`k = 3` vs. `4 ≤ k`) for `wp-vertex-coloring-game.R1.H2.R2.H2`

Unconditionally derives `5 ≤ n` from `5 ≤ (Finset.univ.filter fun w => s w = none).card` via
`Finset.card_le_univ`, and splits the remaining non-complete-multipartite game-chromatic
monotonicity step cleanly by color count `k`:
- `H1`: base open threshold `k = 3` (lifting a 3-color Alice winning position to 4 colors);
- `H2`: higher color counts `4 ≤ k`.
-/

namespace OMA.R_wp_vertex_coloring_game_R1_H2_R2_H2_R1

open Function OMA.S_wp_vertex_coloring_game OMA.R_wp_vertex_coloring_game_R1_H2_R2

/-- Base open threshold `k = 3` (3 colors to 4 colors, `5 ≤ n`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 5 ≤ n →
    (¬ ∃ part : Fin n → Fin n, ∀ x y, G.Adj x y ↔ part x ≠ part y) →
    ∀ (s : Fin n → Option (Fin 3)),
    (∀ x y c, G.Adj x y → s x = some c → s y ≠ some c) →
    (∀ c, ∃ w, s w = some c) → AliceWinsFrom G 3 .bob s →
    ∀ (e : Fin 3 ↪ Fin 4) (v : Fin n) (d : Fin 4),
    s v = none → d ∉ Set.range e →
    5 ≤ (Finset.univ.filter fun w => s w = none).card →
    AliceWinsFrom G 4 .alice (update ((Option.map e) ∘ s) v (some d))

/-- Higher color counts `4 ≤ k` (`5 ≤ n`). -/
def H2 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 5 ≤ n → 4 ≤ k →
    (¬ ∃ part : Fin n → Fin n, ∀ x y, G.Adj x y ↔ part x ≠ part y) →
    ∀ (s : Fin n → Option (Fin k)),
    (∀ x y c, G.Adj x y → s x = some c → s y ≠ some c) →
    (∀ c, ∃ w, s w = some c) → AliceWinsFrom G k .bob s →
    ∀ (e : Fin k ↪ Fin (k + 1)) (v : Fin n) (d : Fin (k + 1)),
    s v = none → d ∉ Set.range e →
    5 ≤ (Finset.univ.filter fun w => s w = none).card →
    AliceWinsFrom G (k + 1) .alice (update ((Option.map e) ∘ s) v (some d))

theorem main : H1 → H2 → OMA.R_wp_vertex_coloring_game_R1_H2_R2.H2 := by
  intro h1 h2 n k G inst hk hncm s hprop hsurj hwin e v d hsv hd h5
  have hn5 : 5 ≤ n := by
    have hle := Finset.card_le_univ (Finset.univ.filter fun w : Fin n => s w = none)
    rw [Fintype.card_fin] at hle
    omega
  by_cases hk3 : k = 3
  · subst hk3
    exact h1 n G hn5 hncm s hprop hsurj hwin e v d hsv hd h5
  · exact h2 n k G hn5 (by omega) hncm s hprop hsurj hwin e v d hsv hd h5

end OMA.R_wp_vertex_coloring_game_R1_H2_R2_H2_R1
