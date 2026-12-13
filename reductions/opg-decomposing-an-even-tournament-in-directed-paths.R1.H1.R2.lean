import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R1

/-!
# Reduction of Even-Tournament Path Decomposition (`R1.H1`) Discharging `|V| = 0` and Splitting `2 ≤ |V| ≤ 8` vs `10 ≤ |V|`

Discharges the empty tournament (`Fintype.card V = 0`) unconditionally via `L = []`, and splits
nonempty even tournaments into small orders (`2 ≤ |V| ≤ 8`) and larger orders (`10 ≤ |V|`).
-/

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths

namespace OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1_H1_R2

/-- Directed-path arc decomposition for small nonempty even tournaments (`2 ≤ |V| ≤ 8`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) → 2 ≤ Fintype.card V → Fintype.card V ≤ 8 →
    ∃ L : List (List V),
      L.Nodup ∧
      (∀ l ∈ L, 2 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip l.tail, D.Adj p.1 p.2) ∧
      (∀ u v : V, D.Adj u v → ∃! l : List V, l ∈ L ∧ (u, v) ∈ l.zip l.tail) ∧
      L.length = ∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
        (Finset.univ.filter (fun w => D.Adj w v)).card)

/-- Directed-path arc decomposition for larger even tournaments (`10 ≤ |V|`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) → 10 ≤ Fintype.card V →
    ∃ L : List (List V),
      L.Nodup ∧
      (∀ l ∈ L, 2 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip l.tail, D.Adj p.1 p.2) ∧
      (∀ u v : V, D.Adj u v → ∃! l : List V, l ∈ L ∧ (u, v) ∈ l.zip l.tail) ∧
      L.length = ∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
        (Finset.univ.filter (fun w => D.Adj w v)).card)

theorem main : H1 → H2 →
    OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1.H1 := by
  intro h1 h2 V _ _ D _ htour heven
  by_cases h0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    refine ⟨[], List.nodup_nil, by simp, fun u => isEmptyElim u, by simp⟩
  · obtain ⟨k, hk⟩ := heven
    by_cases hle8 : Fintype.card V ≤ 8
    · exact h1 V D htour ⟨k, hk⟩ (by omega) hle8
    · exact h2 V D htour ⟨k, hk⟩ (by omega)

end OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1_H1_R2
