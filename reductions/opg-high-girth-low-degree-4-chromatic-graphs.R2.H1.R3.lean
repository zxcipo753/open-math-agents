import OMAReductions.R_opg_high_girth_low_degree_4_chromatic_graphs_R2

/-!
Two permutations give four possible moves at each point. Seek an action
with no short reduced returns in which every independent set misses an
odd closed walk. The latter condition rules out three colours, since
the other two colours would have to alternate along that walk.

The action may be infinite. Taking a limit of colourings of initial
segments produces a finite obstruction by contradiction. We then
minimize its edge set. Deleting any remaining edge gives a colourable
graph in which the two exposed endpoints are forced to agree.
-/

namespace OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2_H1_R3

open SimpleGraph Filter
open scoped Classical

private lemma no_fixed {p : Bool → Equiv.Perm ℕ} {g : ℕ} (hg : 6 ≤ g) (h : (∀ w : List (Bool × Bool), w ≠ [] → w.length < g →
      w.IsChain (fun a b => a.1 ≠ b.1 ∨ a.2 = b.2) →
      ∀ x : ℕ, w.foldl
        (fun y a => if a.2 then p a.1 y else (p a.1).symm y) x ≠ x))
    (i : Bool) (x : ℕ) : p i x ≠ x :=
  h [(i,true)] (by simp) (by simp; omega) (by simp) x

private lemma forward {p : Bool → Equiv.Perm ℕ} {g : ℕ} (hg : 6 ≤ g) (h : (∀ w : List (Bool × Bool), w ≠ [] → w.length < g →
      w.IsChain (fun a b => a.1 ≠ b.1 ∨ a.2 = b.2) →
      ∀ x : ℕ, w.foldl
        (fun y a => if a.2 then p a.1 y else (p a.1).symm y) x ≠ x))
    (i : Bool) (x : ℕ) : (fromRel (fun x y => ∃ i, p i x = y)).Adj x (p i x) :=
  (fromRel_adj ..).mpr ⟨(no_fixed hg h i x).symm, Or.inl ⟨i,rfl⟩⟩

private lemma odd_walk {f : ℕ → Fin 3} {k : ℕ}
    (avoid : ∀ j ≤ 2*k+1, f j ≠ 0)
    (proper : ∀ j < 2*k+1, f j ≠ f (j+1)) : f (2*k+1) ≠ f 0 := by
  have even_pos (i : ℕ) (hi : i ≤ k) : f (2*i) = f 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have a := avoid (2*i) (by omega)
      have b := avoid (2*i+1) (by omega)
      have c := avoid (2*i+2) (by omega)
      have d := proper (2*i) (by omega)
      have e := proper (2*i+1) (by omega)
      have alt : ∀ u v w : Fin 3, u ≠ 0 → v ≠ 0 → w ≠ 0 → u ≠ v → v ≠ w → w = u := by
        decide
      rw [show 2*(i+1) = 2*i+2 by omega]
      exact (alt _ _ _ a b c d e).trans (ih (by omega))
  rw [← even_pos k le_rfl]
  exact (proper (2*k) (by omega)).symm

private lemma obstruction {p : Bool → Equiv.Perm ℕ} {g : ℕ} (hg : 6 ≤ g) (hp : (∀ w : List (Bool × Bool), w ≠ [] → w.length < g →
      w.IsChain (fun a b => a.1 ≠ b.1 ∨ a.2 = b.2) →
      ∀ x : ℕ, w.foldl
        (fun y a => if a.2 then p a.1 y else (p a.1).symm y) x ≠ x))
    (hodd : ∀ S : Set ℕ, (∀ i x, x ∈ S → p i x ∉ S) →
      ∃ (k : ℕ) (f : ℕ → ℕ), f (2*k+1) = f 0 ∧
        (∀ j ≤ 2*k+1, f j ∉ S) ∧
        ∀ j < 2*k+1, ∃ a : Bool × Bool,
          (if a.2 then p a.1 (f j) else (p a.1).symm (f j)) = f (j+1)) :
    ¬ (fromRel (fun x y => ∃ i, p i x = y)).Colorable 3 := by
  rintro ⟨c⟩
  obtain ⟨k,f,ret,out,walk⟩ := hodd {x | c x = 0}
    (fun i x hx hy => c.valid (forward hg hp i x)
      ((show c x = 0 from hx).trans (show c (p i x) = 0 from hy).symm))
  refine odd_walk (f := fun j => c (f j)) (k := k) out ?_ (congrArg c ret)
  intro j hj
  obtain ⟨⟨i,b⟩,he⟩ := walk j hj
  rw [← he]
  apply c.valid
  cases b
  · change (fromRel (fun x y => ∃ i, p i x = y)).Adj (f j) ((p i).symm (f j))
    simpa using (forward hg hp i ((p i).symm (f j))).symm
  · exact forward hg hp i (f j)

private lemma finite_obstruction (G : SimpleGraph ℕ) (bad : ¬ G.Colorable 3) :
    ∃ n : ℕ, ¬ (G.comap (Fin.val : Fin n → ℕ)).Colorable 3 := by
  by_contra! hc
  apply bad
  let c (n : ℕ) := Classical.choice (hc n)
  let F (x n : ℕ) : Fin 3 := if hx : x < n then c n ⟨x,hx⟩ else 0
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have constant (x : ℕ) : ∃ i, ∀ᶠ n in (U : Filter ℕ), F x n = i := by
    have h : ∃ᶠ n in (U : Filter ℕ), ∃ i, F x n = i :=
      (Eventually.of_forall fun n => ⟨F x n,rfl⟩).frequently
    obtain ⟨i,hi⟩ := frequently_exists.mp h
    exact ⟨i,Ultrafilter.frequently_iff_eventually.mp hi⟩
  choose f hf using constant
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy eq
  have hx : ∀ᶠ n in (U : Filter ℕ), x < n :=
    (eventually_gt_atTop x).filter_mono (Ultrafilter.of_le _)
  have hy : ∀ᶠ n in (U : Filter ℕ), y < n :=
    (eventually_gt_atTop y).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n,⟨ax,ay⟩,ex,ey⟩ := ((hx.and hy).and ((hf x).and (hf y))).exists
  simp only [F, dif_pos ax, dif_pos ay] at ex ey
  exact (c n).valid (show (G.comap (Fin.val : Fin n → ℕ)).Adj ⟨x,ax⟩ ⟨y,ay⟩ from hxy)
    (ex.trans (eq.trans ey.symm))

private lemma critical {n : ℕ} (G : SimpleGraph (Fin n)) (bad : ¬ G.Colorable 3) :
    ∃ (D : SimpleGraph (Fin n)) (x y : Fin n), x ≠ y ∧ D.Colorable 3 ∧
      (∀ c : D.Coloring (Fin 3), c x = c y) ∧ D ⊔ edge x y ≤ G := by
  have smaller {A B : SimpleGraph (Fin n)} (lt : A < B) :
      A.edgeFinset.card < B.edgeFinset.card :=
    Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt)
  let pool := {K : SimpleGraph (Fin n) | K ≤ G ∧ ¬ K.Colorable 3}
  obtain ⟨K,⟨sub,no⟩,least⟩ := Set.exists_min_image pool
    (fun K => K.edgeFinset.card) (Set.toFinite _) ⟨G,le_rfl,bad⟩
  have ne : K ≠ ⊥ := by
    rintro rfl
    exact no ⟨Coloring.mk (fun _ => 0) (by simp)⟩
  obtain ⟨x,y,xy⟩ := ne_bot_iff_exists_adj.mp ne
  let D := K.deleteEdges {s(x,y)}
  have lt : D < K := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    exact (deleteEdges_adj.mp (h xy)).2 rfl
  refine ⟨D,x,y,xy.ne,?_,?_,(sup_le lt.le ((edge_le_iff K).mpr (.inr xy))).trans sub⟩
  · by_contra h
    exact (smaller lt).not_ge
      (least D ⟨lt.le.trans sub,h⟩)
  · intro c
    by_contra diff
    apply no
    refine ⟨Coloring.mk c ?_⟩
    intro u v uv
    by_cases eq : s(u,v) = s(x,y)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact diff
      · exact Ne.symm diff
    · exact c.valid (deleteEdges_adj.mpr ⟨uv,eq⟩)

private lemma four_moves {p : Bool → Equiv.Perm ℕ} {n : ℕ} {K : SimpleGraph (Fin n)}
    (sub : K ≤ (fromRel (fun x y => ∃ i, p i x = y)).comap Fin.val) (v : Fin n) :
    Nat.card (K.neighborSet v) ≤ 4 := by
  let A : Finset ℕ := {p false v, p true v, (p false).symm v, (p true).symm v}
  have mem (w : K.neighborSet v) : w.val.val ∈ A := by
    have h : (fromRel (fun x y => ∃ i, p i x = y)).Adj v.val w.val.val := sub w.property
    rcases (fromRel_adj ..).mp h with ⟨_,⟨i,e⟩ | ⟨i,e⟩⟩
    · cases i <;> simp [A, ← e]
    · have q := (p i).symm_apply_eq.mpr e.symm
      cases i <;> simp [A, ← q]
  let f : K.neighborSet v → A := fun w => ⟨w.val.val,mem w⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg Subtype.val e))
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_le_four

/-- Find two permutations such that every set avoiding its two images
leaves an odd closed walk in its complement, with short returns excluded. -/
def H1 : Prop :=
  ∀ g : ℕ, 6 ≤ g → ∃ p : Bool → Equiv.Perm ℕ, (∀ w : List (Bool × Bool), w ≠ [] → w.length < g →
      w.IsChain (fun a b => a.1 ≠ b.1 ∨ a.2 = b.2) →
      ∀ x : ℕ, w.foldl
        (fun y a => if a.2 then p a.1 y else (p a.1).symm y) x ≠ x) ∧
    ∀ S : Set ℕ, (∀ i x, x ∈ S → p i x ∉ S) →
      ∃ (k : ℕ) (f : ℕ → ℕ), f (2*k+1) = f 0 ∧
        (∀ j ≤ 2*k+1, f j ∉ S) ∧
        ∀ j < 2*k+1, ∃ a : Bool × Bool,
          (if a.2 then p a.1 (f j) else (p a.1).symm (f j)) = f (j+1)

/-- Read a short simple cycle as a reduced word fixing a point. -/
def H2 : Prop :=
  ∀ (p : Bool → Equiv.Perm ℕ) (g : ℕ), 6 ≤ g → (∀ w : List (Bool × Bool), w ≠ [] → w.length < g →
      w.IsChain (fun a b => a.1 ≠ b.1 ∨ a.2 = b.2) →
      ∀ x : ℕ, w.foldl
        (fun y a => if a.2 then p a.1 y else (p a.1).symm y) x ≠ x) →
    (g : ℕ∞) ≤ (fromRel (fun x y => ∃ i, p i x = y)).egirth

theorem main : H1 → H2 → OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2.H1 := by
  intro build readCycle g hg
  obtain ⟨p,hp,hodd⟩ := build g hg
  have bad := obstruction hg hp hodd
  obtain ⟨n,hn⟩ := finite_obstruction _ bad
  obtain ⟨D,x,y,ne,yes,same,sub⟩ := critical _ hn
  refine ⟨Fin n,inferInstance,D,x,y,ne,yes,same,four_moves sub,?_⟩
  refine le_trans ?_ (egirth_anti sub)
  apply le_egirth.mpr
  intro a w hw
  let j := Hom.comap (Fin.val : Fin n → ℕ) (fromRel (fun x y => ∃ i, p i x = y))
  have inj : Function.Injective j := Fin.val_injective
  have h := (readCycle p g hg hp).trans (egirth_le_length (hw.map inj))
  simpa only [Walk.length_map] using h

end OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R2_H1_R3

