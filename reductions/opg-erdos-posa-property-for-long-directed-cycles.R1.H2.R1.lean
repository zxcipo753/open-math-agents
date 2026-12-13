import OMAReductions.R_opg_erdos_posa_property_for_long_directed_cycles_R1

/-!
# Reduction of the Erdős–Pósa Property for Long Directed Cycles (Non-Semicomplete Digraphs)

Unconditionally discharges the base packing counts `n = 0` and `n = 1` with hitting-set bound
`t = 0` (every digraph trivially packs `0` cycles, and either contains a single directed cycle of
length `≥ ℓ` or has no such cycle and is hit by `∅`), and splits `n ≥ 2` into:
- `H1`: `ℓ = 2` (all directed cycles, settled by Reed–Robertson–Seymour–Thomas), and
- `H2`: `3 ≤ ℓ` (long directed cycles, open).
-/

namespace OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1_H2_R1

open OMA.S_opg_erdos_posa_property_for_long_directed_cycles

private lemma case_n_zero (ℓ : ℕ) (V : Type) [Fintype V] (D : Digraph V) :
    (∃ (len : Fin 0 → ℕ) (C : (j : Fin 0) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ 0 ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        IsDirectedCycle D c → ∃ i, c i ∈ T) := by
  exact Or.inl ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩

private lemma case_n_one (ℓ : ℕ) (V : Type) [Fintype V] (D : Digraph V) :
    (∃ (len : Fin 1 → ℕ) (C : (j : Fin 1) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ 0 ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        IsDirectedCycle D c → ∃ i, c i ∈ T) := by
  classical
  by_cases hex : ∃ (m : ℕ) (c : Fin m → V), ℓ ≤ m ∧ IsDirectedCycle D c
  · obtain ⟨m, c, hm, hc⟩ := hex
    refine Or.inl ⟨fun _ => m, fun _ => c, fun _ => ⟨hm, hc⟩, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  · push Not at hex
    refine Or.inr ⟨∅, by simp, fun m c hm hc => ?_⟩
    exact absurd hc (hex m c hm)

/-- Non-semicomplete digraphs for `ℓ = 2` (all directed cycles) and `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V),
    (∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, 2 ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t ∧ ∀ (m : ℕ) (c : Fin m → V), 2 ≤ m →
        IsDirectedCycle D c → ∃ i, c i ∈ T)

/-- Non-semicomplete digraphs for `ℓ ≥ 3` (long directed cycles) and `n ≥ 2`. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 3 ≤ ℓ → ∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V),
    (∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        IsDirectedCycle D c → ∃ i, c i ∈ T)

theorem main : H1 → H2 → OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1.H2 := by
  intro h1 h2 ℓ hℓ n
  match n with
  | 0 => exact ⟨0, fun V _ D _ => case_n_zero ℓ V D⟩
  | 1 => exact ⟨0, fun V _ D _ => case_n_one ℓ V D⟩
  | n + 2 =>
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      exact h1 (n + 2) (by omega)
    · exact h2 ℓ (by omega) (n + 2) (by omega)

end OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1_H2_R1
