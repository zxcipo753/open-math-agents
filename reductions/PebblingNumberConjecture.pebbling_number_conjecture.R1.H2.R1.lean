import OMAReductions.R_PebblingNumberConjecture_pebbling_number_conjecture_R1

/-!
# Immediate Root & Neighbor Discharges (`D r ≥ 1`, `∃ u adj r, D u ≥ 2`) and Bipartite-Factor Split for Graham's Pebbling Conjecture (`R1.H2`)

Unconditionally discharges two local cases of the product pebbling certificate
`PebblingNumberConjecture.pebbling_number_conjecture.R1.H2`:
1. If `1 ≤ D r` (the target root already holds a pebble), the empty move multiset `F = 0`
   satisfies all vertex balance inequalities directly, forcing `D r = 0`.
2. If some neighbor `u` of `r` in `G □ H` holds at least `2` pebbles (`(G □ H).Adj u r ∧ 2 ≤ D u`),
   the single-move multiset `F = {(u, r)}` delivers a pebble to `r` directly, forcing
   `∀ u, (G □ H).Adj u r → D u ≤ 1`.

Splits the remaining configurations (`D r = 0`, all neighbors of `r` having at most `1` pebble) into:
- `H1`: at least one factor graph is bipartite (`G.Colorable 2 ∨ H.Colorable 2`);
- `H2`: both factor graphs are non-bipartite (`¬ G.Colorable 2 ∧ ¬ H.Colorable 2`).
-/

namespace OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1_H2_R1

open PebblingNumberConjecture
open scoped SimpleGraph

/-- At least one factor graph is bipartite (`D r = 0`, neighbors of `r` have `≤ 1` pebble). -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
    (G.Colorable 2 ∨ H.Colorable 2) →
    ∀ D : V × W → ℕ, NumberOfPebbles D = PebblingNumber G * PebblingNumber H →
    ∀ r : V × W, D r = 0 → (∀ u : V × W, (G □ H).Adj u r → D u ≤ 1) →
    ∃ F : Multiset ((V × W) × (V × W)),
      (∀ e ∈ F, (G □ H).Adj e.1 e.2) ∧
      ∀ v, (if v = r then 1 else 0) + 2 * (F.map Prod.fst).count v ≤ D v + (F.map Prod.snd).count v

/-- Both factor graphs are non-bipartite (`D r = 0`, neighbors of `r` have `≤ 1` pebble). -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
    (¬ G.Colorable 2 ∧ ¬ H.Colorable 2) →
    ∀ D : V × W → ℕ, NumberOfPebbles D = PebblingNumber G * PebblingNumber H →
    ∀ r : V × W, D r = 0 → (∀ u : V × W, (G □ H).Adj u r → D u ≤ 1) →
    ∃ F : Multiset ((V × W) × (V × W)),
      (∀ e ∈ F, (G □ H).Adj e.1 e.2) ∧
      ∀ v, (if v = r then 1 else 0) + 2 * (F.map Prod.fst).count v ≤ D v + (F.map Prod.snd).count v

theorem main :
    H1 → H2 → OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1.H2 := by
  intro h1 h2 V W _ _ _ _ G H hG hH D hD r
  by_cases hr : 1 ≤ D r
  · refine ⟨0, fun e he => absurd he (Multiset.notMem_zero e), fun v => ?_⟩
    simp only [Multiset.map_zero, Multiset.count_zero, mul_zero, add_zero]
    split_ifs with hvr
    · subst hvr; exact hr
    · exact Nat.zero_le _
  · have hr0 : D r = 0 := by omega
    by_cases hnbr : ∃ u : V × W, (G □ H).Adj u r ∧ 2 ≤ D u
    · obtain ⟨u, hur, hDu⟩ := hnbr
      have hne : u ≠ r := (G □ H).ne_of_adj hur
      refine ⟨{(u, r)}, ?_, fun v => ?_⟩
      · intro e he
        rw [Multiset.mem_singleton] at he
        subst he
        exact hur
      · simp only [Multiset.map_singleton, Multiset.count_singleton]
        by_cases hvr : v = r
        · subst hvr
          simp [hne.symm]
        · by_cases hvu : v = u
          · subst hvu
            simp [hne, hDu]
          · simp [hvr, hvu]
    · push Not at hnbr
      have hnbr1 : ∀ u : V × W, (G □ H).Adj u r → D u ≤ 1 := fun u hu => by
        have := hnbr u hu
        omega
      by_cases hbip : G.Colorable 2 ∨ H.Colorable 2
      · exact h1 G H hG hH hbip D hD r hr0 hnbr1
      · rw [not_or] at hbip
        exact h2 G H hG hH hbip D hD r hr0 hnbr1

end OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1_H2_R1
