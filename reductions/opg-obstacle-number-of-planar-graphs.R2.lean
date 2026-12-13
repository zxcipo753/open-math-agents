import OMAStatements.S_opg_obstacle_number_of_planar_graphs

/-!
# Monotonicity, Moment-Curve Complete-Graph Discharge, and Bipartite vs. Non-Bipartite Split for Planar Obstacle Number

Unconditionally establishes two structural properties of `ObstacleDrawing`:
1. Monotonicity in the obstacle budget: if `k₁ ≤ k₂` and `ObstacleDrawing G k₁`, then
   `ObstacleDrawing G k₂` (padding the extra `k₂ - k₁` obstacle slots with `∅`).
2. Complete-graph discharge: every complete finite graph (`∀ a b, a ≠ b → G.Adj a b`, covering all
   graphs on `≤ 1` vertex as well as `K₂, K₃, K₄`) admits a `0`-obstacle drawing via the parabola
   moment curve `i ↦ (i, i^2)` (strictly in general position, no three collinear) and empty
   obstacles `O = fun _ => ∅`.
3. Splits the remaining non-complete planar graphs (`∃ a b, a ≠ b ∧ ¬ G.Adj a b`, which forces
   `2 ≤ Fintype.card V`) into:
   - `H1`: bipartite non-complete planar graphs (`G.Colorable 2`);
   - `H2`: non-bipartite non-complete planar graphs (`¬ G.Colorable 2`).
-/

namespace OMA.R_opg_obstacle_number_of_planar_graphs_R2

open OMA.S_opg_obstacle_number_of_planar_graphs

private lemma obstacleDrawing_mono {V : Type} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : ObstacleDrawing G k₁) : ObstacleDrawing G k₂ := by
  obtain ⟨f, O, hinj, hgp, hpoly, hdisj, hadj⟩ := h
  let O' : Fin k₂ → Set Point := fun i =>
    if hi : i.val < k₁ then O ⟨i.val, hi⟩ else ∅
  refine ⟨f, O', hinj, hgp, ?_, ?_, ?_⟩
  · intro i
    dsimp only [O']
    split_ifs with hi
    · exact hpoly ⟨i.val, hi⟩
    · exact Or.inl rfl
  · intro i j hij
    dsimp only [O']
    split_ifs with hi hj
    · exact hdisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun heq => hij (Fin.ext (congrArg (Fin.val : Fin k₁ → ℕ) heq)))
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  · intro a b hab
    rw [hadj a b hab]
    constructor
    · intro hall i
      dsimp only [O']
      split_ifs with hi
      · exact hall ⟨i.val, hi⟩
      · exact Set.disjoint_empty _
    · intro hall i
      have hi := hall ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
      dsimp only [O'] at hi
      rwa [dif_pos i.isLt] at hi

private lemma complete_obstacleDrawing_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcomp : ∀ a b : V, a ≠ b → G.Adj a b) : ObstacleDrawing G 0 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Point := fun v => (((e v).val : ℝ), ((e v).val : ℝ) ^ 2)
  refine ⟨f, fun i => Fin.elim0 i, ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  · intro a b hab
    have h1 : ((e a).val : ℝ) = ((e b).val : ℝ) := congrArg Prod.fst hab
    have h2 : (e a).val = (e b).val := by exact_mod_cast h1
    exact e.injective (Fin.ext h2)
  · intro a b c hab hac hbc hcol
    unfold Collinear3 at hcol
    dsimp only [f] at hcol
    set x : ℝ := ((e a).val : ℝ)
    set y : ℝ := ((e b).val : ℝ)
    set z : ℝ := ((e c).val : ℝ)
    have hxy : x ≠ y := fun h => hab (e.injective (Fin.ext (Nat.cast_injective (R := ℝ) h)))
    have hxz : x ≠ z := fun h => hac (e.injective (Fin.ext (Nat.cast_injective (R := ℝ) h)))
    have hyz : y ≠ z := fun h => hbc (e.injective (Fin.ext (Nat.cast_injective (R := ℝ) h)))
    have hfac : (y - x) * (z - x) * (z - y) = 0 := by
      have : (y - x) * (z ^ 2 - x ^ 2) - (y ^ 2 - x ^ 2) * (z - x) =
          (y - x) * (z - x) * (z - y) := by ring
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact hxy (by linarith)
      · exact hxz (by linarith)
    · exact hyz (by linarith)
  · intro a b hab
    exact ⟨fun _ i => Fin.elim0 i, fun _ => hcomp a b hab⟩

/-- Uniform obstacle bound for bipartite non-complete planar graphs (`2 ≤ |V|`, `G.Colorable 2`). -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → 2 ≤ Fintype.card V →
    (∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) → G.Colorable 2 →
    ObstacleDrawing G k

/-- Uniform obstacle bound for non-bipartite non-complete planar graphs (`2 ≤ |V|`, `¬ G.Colorable 2`). -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → 2 ≤ Fintype.card V →
    (∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) → ¬ G.Colorable 2 →
    ObstacleDrawing G k

theorem main : H1 → H2 → type_of% @OMA.S_opg_obstacle_number_of_planar_graphs.main := by
  classical
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  refine ⟨max k₁ k₂, fun V _ G hP => ?_⟩
  by_cases hcomp : ∀ a b : V, a ≠ b → G.Adj a b
  · exact obstacleDrawing_mono (Nat.zero_le _) (complete_obstacleDrawing_zero G hcomp)
  · push Not at hcomp
    obtain ⟨a, b, hab, hnadj⟩ := hcomp
    have hcard : 2 ≤ Fintype.card V := by
      have hsub : ({a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
      have hle := Finset.card_le_card hsub
      rw [h2, Finset.card_univ] at hle
      exact hle
    by_cases hbip : G.Colorable 2
    · exact obstacleDrawing_mono (le_max_left _ _) (h₁ V G hP hcard ⟨a, b, hab, hnadj⟩ hbip)
    · exact obstacleDrawing_mono (le_max_right _ _) (h₂ V G hP hcard ⟨a, b, hab, hnadj⟩ hbip)

end OMA.R_opg_obstacle_number_of_planar_graphs_R2
