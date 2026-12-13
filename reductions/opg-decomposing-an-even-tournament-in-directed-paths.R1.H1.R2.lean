import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R1

/-!
# Small-Order Discharges (`|V| = 0, 2`) and Transitive vs. Cyclic Split for Even Tournament Path Decomposition (`R1.H1`)

Unconditionally proves `opg-decomposing-an-even-tournament-in-directed-paths.R1.H1` for all even
tournaments with `Fintype.card V < 4`:
1. `Fintype.card V = 0`: the empty list `L = []` vacuously partitions all arcs, and the degree
   excess sum is `0`.
2. `Fintype.card V = 2`: any tournament on two vertices `{u, v}` has a unique arc `u → v`,
   partitioned by the single 2-vertex path `L = [[u, v]]`, with degree excess sum `1 + 0 = 1`.

Reduces the remaining `4 ≤ Fintype.card V` even tournaments cleanly into:
- `H1`: transitive (acyclic) even tournaments (`∀ u v w, D.Adj u v → D.Adj v w → D.Adj u w`)
  of order at least `4`;
- `H2`: non-transitive even tournaments (containing a directed 3-cycle `u → v → w → u`)
  of order at least `4`.
-/

namespace OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1_H1_R2

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths

private lemma card_two_discharge {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj]
    (ht : IsTournament D) (hcard : Fintype.card V = 2) :
    ∃ L : List (List V),
      L.Nodup ∧
      (∀ l ∈ L, 2 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip l.tail, D.Adj p.1 p.2) ∧
      (∀ u v : V, D.Adj u v → ∃! l : List V, l ∈ L ∧ (u, v) ∈ l.zip l.tail) ∧
      L.length = ∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
        (Finset.univ.filter (fun w => D.Adj w v)).card) := by
  obtain ⟨a, b, hab, huniv⟩ : ∃ a b : V, a ≠ b ∧ (Finset.univ : Finset V) = {a, b} := by
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
    exact ⟨a, b, hab, hset⟩
  have hmem_all : ∀ x : V, x = a ∨ x = b := by
    intro x
    have hx : x ∈ ({a, b} : Finset V) := by rw [← huniv]; exact Finset.mem_univ x
    simpa using hx
  obtain ⟨u, v, huv, hadj, huniv'⟩ :
      ∃ u v : V, u ≠ v ∧ D.Adj u v ∧ (Finset.univ : Finset V) = {u, v} := by
    by_cases h : D.Adj a b
    · exact ⟨a, b, hab, h, huniv⟩
    · have hba : D.Adj b a := (ht.2 b a hab.symm).mpr h
      refine ⟨b, a, hab.symm, hba, ?_⟩
      rw [huniv, Finset.pair_comm]
  have hnot_vu : ¬ D.Adj v u := (ht.2 u v huv).mp hadj
  have hmem_uv : ∀ x : V, x = u ∨ x = v := by
    intro x
    have hx : x ∈ ({u, v} : Finset V) := by rw [← huniv']; exact Finset.mem_univ x
    simpa using hx
  have hadj_iff : ∀ x y : V, D.Adj x y ↔ x = u ∧ y = v := by
    intro x y
    constructor
    · intro hxy
      rcases hmem_uv x with rfl | rfl <;> rcases hmem_uv y with rfl | rfl
      · exact absurd hxy (ht.1 _)
      · exact ⟨rfl, rfl⟩
      · exact absurd hxy hnot_vu
      · exact absurd hxy (ht.1 _)
    · rintro ⟨rfl, rfl⟩
      exact hadj
  refine ⟨[[u, v]], by simp, ?_, ?_, ?_⟩
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst hl
    refine ⟨by simp, by simp [huv], ?_⟩
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact hadj
  · intro x y hxy
    have ⟨hx, hy⟩ := (hadj_iff x y).mp hxy
    rw [hx, hy]
    refine ⟨[u, v], ⟨by simp, by simp⟩, ?_⟩
    rintro l ⟨hl, _⟩
    simpa using hl
  · have hout_u : Finset.univ.filter (fun w => D.Adj u w) = {v} := by
      ext w
      simp [hadj_iff]
    have hin_u : Finset.univ.filter (fun w => D.Adj w u) = ∅ := by
      ext w
      simp [hadj_iff, huv]
    have hout_v : Finset.univ.filter (fun w => D.Adj v w) = ∅ := by
      ext w
      simp [hadj_iff, huv.symm]
    have hin_v : Finset.univ.filter (fun w => D.Adj w v) = {u} := by
      ext w
      simp [hadj_iff]
    let f : V → ℕ := fun x => (Finset.univ.filter (fun w => D.Adj x w)).card -
        (Finset.univ.filter (fun w => D.Adj w x)).card
    have hsum : ∑ x : V, f x = f u + f v := by
      rw [huniv']
      exact Finset.sum_pair huv
    change [[u, v]].length = ∑ x : V, f x
    rw [hsum]
    dsimp only [f]
    rw [hout_u, hin_u, hout_v, hin_v]
    simp

/-- Transitive (acyclic) even tournaments of order at least 4. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) → 4 ≤ Fintype.card V →
    (∀ u v w : V, D.Adj u v → D.Adj v w → D.Adj u w) →
    ∃ L : List (List V),
      L.Nodup ∧
      (∀ l ∈ L, 2 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip l.tail, D.Adj p.1 p.2) ∧
      (∀ u v : V, D.Adj u v → ∃! l : List V, l ∈ L ∧ (u, v) ∈ l.zip l.tail) ∧
      L.length = ∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
        (Finset.univ.filter (fun w => D.Adj w v)).card)

/-- Non-transitive even tournaments (containing a directed 3-cycle) of order at least 4. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Even (Fintype.card V) → 4 ≤ Fintype.card V →
    (∃ u v w : V, D.Adj u v ∧ D.Adj v w ∧ D.Adj w u) →
    ∃ L : List (List V),
      L.Nodup ∧
      (∀ l ∈ L, 2 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip l.tail, D.Adj p.1 p.2) ∧
      (∀ u v : V, D.Adj u v → ∃! l : List V, l ∈ L ∧ (u, v) ∈ l.zip l.tail) ∧
      L.length = ∑ v : V, ((Finset.univ.filter (fun w => D.Adj v w)).card -
        (Finset.univ.filter (fun w => D.Adj w v)).card)

theorem main : H1 → H2 → OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1.H1 := by
  intro h1 h2 V _ _ D _ ht he
  obtain ⟨k, hk⟩ := he
  by_cases h0 : Fintype.card V = 0
  · have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    refine ⟨[], by simp, by simp, fun u => hE.elim u, ?_⟩
    simp
  · by_cases h2c : Fintype.card V = 2
    · exact card_two_discharge D ht h2c
    · have h4 : 4 ≤ Fintype.card V := by omega
      by_cases htr : ∀ u v w : V, D.Adj u v → D.Adj v w → D.Adj u w
      · exact h1 V D ht ⟨k, hk⟩ h4 htr
      · push Not at htr
        obtain ⟨u, v, w, huv, hvw, hnuw⟩ := htr
        have huw_ne : u ≠ w := by
          rintro rfl
          exact ((ht.2 u v (by rintro rfl; exact ht.1 u huv)).mp huv) hvw
        have hwu : D.Adj w u := (ht.2 w u huw_ne.symm).mpr hnuw
        exact h2 V D ht ⟨k, hk⟩ h4 ⟨u, v, w, huv, hvw, hwu⟩

end OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1_H1_R2
