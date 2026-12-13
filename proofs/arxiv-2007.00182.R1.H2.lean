import OMAReductions.R_arxiv_2007_00182_R1

namespace ExactLabelling

open SimpleGraph

/-- The sum of a labelling along the darts of a walk. -/
def wsum {V A : Type} [AddCommGroup A] {G : SimpleGraph V} (d : V → V → A) :
    {u v : V} → G.Walk u v → A
  | _, _, Walk.nil => 0
  | u, _, Walk.cons (v := w) _ p => d u w + wsum d p

theorem wsum_append {V A : Type} [AddCommGroup A] {G : SimpleGraph V} (d : V → V → A)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    wsum d (p.append q) = wsum d p + wsum d q := by
  induction p with
  | nil => simp [wsum]
  | cons h p ih => simp [wsum, ih, add_assoc]

theorem wsum_reverse {V A : Type} [AddCommGroup A] {G : SimpleGraph V} (d : V → V → A)
    (anti : ∀ x y, G.Adj x y → d x y = -d y x) {u v : V} (p : G.Walk u v) :
    wsum d p.reverse = -wsum d p := by
  induction p with
  | nil => simp [wsum]
  | cons h p ih =>
    rw [Walk.reverse_cons, wsum_append, ih]
    simp only [wsum, add_zero]
    rw [anti _ _ h.symm]
    abel

theorem sum_getVert_eq_wsum {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (d : V → V → A) {u v : V} (p : G.Walk u v) :
    ∑ i ∈ Finset.range p.length, d (p.getVert i) (p.getVert (i + 1)) = wsum d p := by
  induction p with
  | nil => simp [wsum]
  | cons h p ih =>
    rw [Walk.length_cons, Finset.sum_range_succ']
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero, zero_add]
    rw [ih, wsum, add_comm]

theorem cons_path_wsum {V A : Type} [AddCommGroup A] {G : SimpleGraph V} (d : V → V → A)
    (anti : ∀ x y, G.Adj x y → d x y = -d y x)
    (cyc : ∀ (v : V) (w : G.Walk v v), w.IsCycle → wsum d w = 0)
    {u w : V} (ha : G.Adj u w) (q : G.Walk w u) (hq : q.IsPath) :
    d u w + wsum d q = 0 := by
  cases q with
  | nil => exact absurd rfl ha.ne
  | @cons _ x _ hb q' =>
    by_cases hx : x = u
    · subst hx
      have hn : q' = Walk.nil := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp ((Walk.cons_isPath_iff _ _).mp hq).1)
      subst hn
      simp only [wsum, add_zero]
      rw [anti _ _ ha]
      abel
    · have hc : (Walk.cons ha (Walk.cons hb q')).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hq, ?_⟩
        intro he
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with he | he
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ha.ne h1
          · exact hx h1.symm
        · exact ((Walk.cons_isPath_iff _ _).mp hq).2 (Walk.snd_mem_support_of_mem_edges _ he)
      have := cyc u _ hc
      simpa only [wsum] using this

theorem wsum_bypass {V A : Type} [AddCommGroup A] [DecidableEq V] {G : SimpleGraph V}
    (d : V → V → A) (anti : ∀ x y, G.Adj x y → d x y = -d y x)
    (cyc : ∀ (v : V) (w : G.Walk v v), w.IsCycle → wsum d w = 0)
    {u v : V} (p : G.Walk u v) : wsum d p.bypass = wsum d p := by
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · have hsplit := congrArg (wsum d) (Walk.take_spec p.bypass hs)
      rw [wsum_append] at hsplit
      have h0 := cons_path_wsum d anti cyc ha _ ((Walk.bypass_isPath p).takeUntil hs)
      rw [wsum, ← ih, ← hsplit]
      rw [← add_assoc, h0, zero_add]
    · simp only [wsum, ih]

theorem wsum_closed {V A : Type} [AddCommGroup A] {G : SimpleGraph V} (d : V → V → A)
    (anti : ∀ x y, G.Adj x y → d x y = -d y x)
    (cyc : ∀ (v : V) (w : G.Walk v v), w.IsCycle → wsum d w = 0)
    {u : V} (p : G.Walk u u) : wsum d p = 0 := by
  classical
  rw [← wsum_bypass d anti cyc p, Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp (Walk.bypass_isPath p))]
  rfl

theorem exact_of_cycles {V A : Type} [AddCommGroup A] (G : SimpleGraph V) (d : V → V → A)
    (anti : ∀ x y, G.Adj x y → d x y = -d y x)
    (cyc : ∀ (v : V) (w : G.Walk v v), w.IsCycle →
      ∑ i ∈ Finset.range w.length, d (w.getVert i) (w.getVert (i + 1)) = 0) :
    ∃ f : V → A, ∀ x y, G.Adj x y → f x - f y = d x y := by
  have cyc' : ∀ (v : V) (w : G.Walk v v), w.IsCycle → wsum d w = 0 := by
    intro v w hw
    rw [← sum_getVert_eq_wsum]
    exact cyc v w hw
  let r : V → V := fun v => Quot.out (G.connectedComponentMk v)
  have hr : ∀ v, G.Reachable (r v) v := fun v => ConnectedComponent.exact (Quot.out_eq _)
  refine ⟨fun v => -wsum d (hr v).some, ?_⟩
  intro x y hxy
  have hrxy : r x = r y :=
    congrArg Quot.out (ConnectedComponent.connectedComponentMk_eq_of_adj hxy)
  have key : ∀ (a b : V) (p : G.Walk a x) (q : G.Walk b y), a = b →
      -wsum d p - -wsum d q = d x y := by
    intro a b p q hab
    subst hab
    have h0 := wsum_closed d anti cyc' (p.append (q.append (Walk.cons hxy.symm Walk.nil)).reverse)
    rw [wsum_append, wsum_reverse d anti, wsum_append] at h0
    simp only [wsum, add_zero] at h0
    rw [anti _ _ hxy.symm] at h0
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
    abel
  exact key _ _ _ _ hrxy

end ExactLabelling

theorem OMA.solution : OMA.R_arxiv_2007_00182_R1.H2 := by
  intro m V _ G d anti cyc
  exact ExactLabelling.exact_of_cycles G d anti cyc
