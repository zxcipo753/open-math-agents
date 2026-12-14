import OMAReductions.R_LatinSquare_latinSquareOrder11Transversal_R1

/-!
Delete two rows and regard each unused column-symbol pair as a vertex.
Its bit specifies which deleted row supplies the pair. Incidences at a
common column or symbol force opposite bits. A nine-row transversal
avoiding two disjoint vertices forces equal bits if the full square has
no transversal. A path reversing one bit therefore certifies a solution
simultaneously for every completion of the rectangle.

The unused pairs form a bipartite graph of degree two. A four-cycle
is an isolated component in that graph. The two search problems below
distinguish the presence of such a component. Neither uses the two
deleted rows or quantifies over completed squares.
-/

namespace OMA.R_LatinSquare_latinSquareOrder11Transversal_R1_H2_R1

open LatinSquare

private abbrev Rect := Fin 9 → Fin 11 → Fin 11
private abbrev Cell := Fin 11 × Fin 11

private def latin (A : Rect) : Prop :=
  (∀ i, Function.Injective (A i)) ∧ ∀ j, Function.Injective fun i => A i j

private def free (A : Rect) (u : Cell) : Prop := ∀ i, A i u.1 ≠ u.2

private def four (A : Rect) : Prop :=
  ∃ j k x y, j ≠ k ∧ x ≠ y ∧ free A (j,x) ∧ free A (j,y) ∧ free A (k,x) ∧ free A (k,y)

private def link (A : Rect) (u v : Cell) : Prop :=
  u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ ∃ f : Fin 9 → Fin 11,
    Function.Injective f ∧ Function.Injective (fun i => A i (f i)) ∧
    ∀ i, f i ≠ u.1 ∧ f i ≠ v.1 ∧ A i (f i) ≠ u.2 ∧ A i (f i) ≠ v.2

private def step (A : Rect) (s t : Cell × Bool) : Prop :=
  free A s.1 ∧ free A t.1 ∧
    ((s.2 = t.2 ∧ link A s.1 t.1) ∨
     (s.2 ≠ t.2 ∧ s.1 ≠ t.1 ∧ (s.1.1 = t.1.1 ∨ s.1.2 = t.1.2)))

private def tailRows (L : LatinSquare 11) : Rect := fun i => L.mat i.succ.succ

private theorem tail_latin (L : LatinSquare 11) : latin (tailRows L) := by
  refine ⟨fun i => L.row_injective _, fun j => ?_⟩
  exact (L.col_injective j).comp ((Fin.succ_injective 10).comp (Fin.succ_injective 9))

private theorem row_choice (L : LatinSquare 11) (u : Cell) (hu : free (tailRows L) u) :
    L.mat 0 u.1 = u.2 ∨ L.mat 1 u.1 = u.2 := by
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective (L.col_injective u.1) u.2
  change L.mat i u.1 = u.2 at hi
  cases i using Fin.cases with
  | zero => exact Or.inl hi
  | succ i =>
    cases i using Fin.cases with
    | zero => exact Or.inr hi
    | succ j => exact (hu j hi).elim

private theorem add_head {n : ℕ} (f : Fin (n+1) → Fin 11)
    (ht : Function.Injective fun i : Fin n => f i.succ)
    (hne : ∀ i : Fin n, f i.succ ≠ f 0) : Function.Injective f := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (hne _ h.symm).elim
  · exact (hne _ h).elim
  · exact congrArg Fin.succ (ht h)

private theorem add_two (f : Fin 11 → Fin 11)
    (ht : Function.Injective fun i : Fin 9 => f i.succ.succ)
    (h01 : f 0 ≠ f 1) (hne : ∀ i : Fin 9, f i.succ.succ ≠ f 0 ∧ f i.succ.succ ≠ f 1) :
    Function.Injective f := by
  refine add_head f (add_head _ ht (fun i => (hne i).2)) ?_
  intro i
  cases i using Fin.cases with
  | zero => exact Ne.symm h01
  | succ j => exact (hne j).1

private theorem complete (L : LatinSquare 11) {u v : Cell} (hl : link (tailRows L) u v)
    (hu : L.mat 0 u.1 = u.2) (hv : L.mat 1 v.1 = v.2) :
    ∃ σ, IsTransversal L σ := by
  obtain ⟨hc, hs, f, hf, hg, avoid⟩ := hl
  let σ : Fin 11 → Fin 11 := Fin.cons u.1 (Fin.cons v.1 f)
  refine ⟨σ, add_two σ ?_ ?_ ?_, add_two (fun i => L.mat i (σ i)) ?_ ?_ ?_⟩
  · exact hf
  · exact hc
  · exact fun i => ⟨(avoid i).1, (avoid i).2.1⟩
  · exact hg
  · change L.mat 0 u.1 ≠ L.mat 1 v.1
    rwa [hu, hv]
  · intro i
    change tailRows L i (f i) ≠ L.mat 0 u.1 ∧ tailRows L i (f i) ≠ L.mat 1 v.1
    rw [hu, hv]
    exact (avoid i).2.2

private theorem reverse_link {A : Rect} {u v : Cell} (h : link A u v) : link A v u := by
  obtain ⟨hc, hs, f, hf, hg, avoid⟩ := h
  refine ⟨hc.symm, hs.symm, f, hf, hg, fun i => ?_⟩
  obtain ⟨a,b,c,d⟩ := avoid i
  exact ⟨b,a,d,c⟩

private theorem distinct (L : LatinSquare 11) (i : Fin 11) {u v : Cell}
    (ne : u ≠ v) (share : u.1 = v.1 ∨ u.2 = v.2)
    (hu : L.mat i u.1 = u.2) (hv : L.mat i v.1 = v.2) : False := by
  apply ne
  rcases share with h | h
  · exact Prod.ext h (hu.symm.trans ((congrArg (L.mat i) h).trans hv))
  · exact Prod.ext (L.row_injective i (hu.trans (h.trans hv.symm))) h

private def mark (L : LatinSquare 11) (s : Cell × Bool) : Prop :=
  s.2 = true ↔ L.mat 0 s.1.1 = s.1.2

private theorem preserve (L : LatinSquare 11) (hn : ¬ ∃ σ, IsTransversal L σ)
    {s t : Cell × Bool} (h : step (tailRows L) s t) : mark L s ↔ mark L t := by
  obtain ⟨hu, hv, h⟩ := h
  have left := row_choice L _ hu
  have right := row_choice L _ hv
  unfold mark
  rcases h with ⟨eq, hl⟩ | ⟨ne, diff, share⟩
  · have iff : L.mat 0 s.1.1 = s.1.2 ↔ L.mat 0 t.1.1 = t.1.2 := by
      constructor
      · intro a
        exact right.resolve_right (fun b => hn (complete L hl a b))
      · intro b
        exact left.resolve_right (fun a => hn (complete L (reverse_link hl) b a))
    rw [eq, iff]
  · have opp : L.mat 0 s.1.1 = s.1.2 ↔ ¬ L.mat 0 t.1.1 = t.1.2 := by
      constructor
      · exact distinct L 0 diff share
      · intro b
        exact left.resolve_right (fun a => distinct L 1 diff share a (right.resolve_left b))
    have bits : s.2 = true ↔ ¬ t.2 = true := by
      revert ne
      generalize s.2 = a
      generalize t.2 = b
      decide +revert
    rw [bits, opp, not_iff_not]

private theorem propagate (L : LatinSquare 11) (hn : ¬ ∃ σ, IsTransversal L σ)
    {s t : Cell × Bool} (path : Relation.ReflTransGen (step (tailRows L)) s t) :
    mark L s ↔ mark L t := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (preserve L hn edge)

/-- Find a sign reversal when the unused pairs include a four-cycle. -/
def H1 : Prop := ∀ A : Rect, latin A → four A →
  ∃ u : Cell, Relation.ReflTransGen (step A) (u, false) (u, true)

/-- Find a sign reversal when all residual cycles have length at least six. -/
def H2 : Prop := ∀ A : Rect, latin A → ¬ four A →
  ∃ u : Cell, Relation.ReflTransGen (step A) (u, false) (u, true)

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareOrder11Transversal_R1.H2 := by
  intro short long L _
  have path : ∃ u : Cell,
      Relation.ReflTransGen (step (tailRows L)) (u, false) (u, true) := by
    by_cases h : four (tailRows L)
    · exact short _ (tail_latin L) h
    · exact long _ (tail_latin L) h
  obtain ⟨u, hu⟩ := path
  by_contra hn
  have contradiction := propagate L hn hu
  simp [mark] at contradiction

end OMA.R_LatinSquare_latinSquareOrder11Transversal_R1_H2_R1
