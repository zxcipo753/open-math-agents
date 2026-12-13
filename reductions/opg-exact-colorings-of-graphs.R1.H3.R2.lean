import OMAReductions.R_opg_exact_colorings_of_graphs_R1

open scoped Sym2 Classical
open Finset
open OMA.S_opg_exact_colorings_of_graphs

namespace OMA.R_opg_exact_colorings_of_graphs_R1_H3_R2

/-!
Use finitely many disjoint rainbow cliques. The edges from one clique to
the infinite remainder have a common label, which may agree with labels
of other cliques or with the background color zero. All edges between
cliques and inside the remainder have color zero.
-/

private def count (b : Finset ℕ) (t n : ℕ → ℕ) : ℕ :=
  (insert 0 ((b.filter fun i => 0 < n i).image t)).card +
    ∑ i ∈ b, (n i).choose 2

private def Required (c m : ℕ) : Prop :=
  ∀ (b : Finset ℕ) (t n : ℕ → ℕ), count b t n = c →
    ∃ x : ℕ → ℕ, (∀ i ∈ b, x i ≤ n i) ∧ count b t x = m

private def edges (A : Finset ℕ) :=
  A.sym2.filter fun e => ¬ e.IsDiag

private lemma edge_mem (A : Finset ℕ) (x y : ℕ) :
    s(x,y) ∈ edges A ↔ x ∈ A ∧ y ∈ A ∧ x ≠ y := by
  simp [edges, mem_sym2_iff, Sym2.mem_iff, and_assoc]

private lemma edge_count (A : Finset ℕ) : (edges A).card = A.card.choose 2 := by
  have h : (A.sym2.filter fun e => e.IsDiag) = A.image (fun a => s(a,a)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp [mem_sym2_iff, Sym2.mem_iff]
      grind
  have inj : Function.Injective (fun a : ℕ => s(a,a)) := by
    intro x y hxy
    simpa [Sym2.eq_iff] using hxy
  have hd := card_filter_add_card_filter_not (s := A.sym2) (fun e => e.IsDiag)
  rw [h, card_image_of_injective _ inj, card_sym2, Nat.choose, Nat.choose_one_right] at hd
  exact Nat.add_left_cancel hd

private def block (n : ℕ → ℕ) (i : ℕ) :=
  (range (n i)).image (Nat.pair i)

private lemma in_block {x i : ℕ} {n : ℕ → ℕ} (h : x ∈ block n i) :
    x.unpair.1 = i := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp h
  simp

private lemma size_block (n : ℕ → ℕ) (i : ℕ) : (block n i).card = n i := by
  have inj : Function.Injective (Nat.pair i) := by
    intro x y h
    simpa using congrArg Nat.unpair h
  rw [block, card_image_of_injective _ inj, card_range]

private abbrev Label := ℕ ⊕ Sym2 ℕ

private noncomputable def pal (b : Finset ℕ) (t n : ℕ → ℕ) (S : Set ℕ) : Finset Label :=
  let A := fun i => (block n i).filter fun x => x ∈ S
  ((insert 0 ((b.filter fun i => 0 < (A i).card).image t)).image Sum.inl) ∪
    ((b.biUnion fun i => edges (A i)).image Sum.inr)

private lemma size_pal (b : Finset ℕ) (t n : ℕ → ℕ) (S : Set ℕ) :
    (pal b t n S).card = count b t (fun i => ((block n i).filter fun x => x ∈ S).card) := by
  let A := fun i => (block n i).filter fun x => x ∈ S
  have dis : (↑b : Set ℕ).PairwiseDisjoint (fun i => edges (A i)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hi hj
      exact hij ((in_block (mem_filter.mp ((edge_mem _ _ _).mp hi).1).1).symm.trans
        (in_block (mem_filter.mp ((edge_mem _ _ _).mp hj).1).1))
  unfold pal count
  dsimp only
  rw [card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective, card_biUnion dis]
  · simp only [edge_count, A]
  · simp [disjoint_left]

private def paint (B : Finset ℕ) (t : ℕ → ℕ) (x y : ℕ) : Label :=
  if x ∈ B then
    if y ∈ B then
      if x.unpair.1 = y.unpair.1 then Sum.inr s(x,y) else Sum.inl 0
    else Sum.inl (t x.unpair.1)
  else if y ∈ B then Sum.inl (t y.unpair.1) else Sum.inl 0

private lemma paint_symm (B : Finset ℕ) (t : ℕ → ℕ) (x y : ℕ) :
    paint B t x y = paint B t y x := by
  unfold paint
  split_ifs <;> simp_all [Sym2.eq_swap]

private lemma paint_range (b : Finset ℕ) (t n : ℕ → ℕ) (S : Set ℕ)
    (hS : S.Infinite) (k : Label) :
    k ∈ pal b t n S ↔
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ paint (b.biUnion (block n)) t x y = k := by
  let B := b.biUnion (block n)
  let A := fun i => (block n i).filter fun x => x ∈ S
  have out := (hS.sdiff B.finite_toSet).nontrivial
  obtain ⟨u, ⟨hu, hu'⟩, v, ⟨hv,hv'⟩, huv⟩ := out
  change u ∉ B at hu'
  change v ∉ B at hv'
  have zero : Sum.inl 0 ∈ pal b t n S := by
    exact mem_union_left _ (mem_image.mpr ⟨0, mem_insert_self _ _, rfl⟩)
  have spoke (x : ℕ) (hx : x ∈ S) (hxB : x ∈ B) :
      Sum.inl (t x.unpair.1) ∈ pal b t n S := by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxB
    rw [in_block hxi]
    exact mem_union_left _ (mem_image.mpr ⟨_, mem_insert_of_mem (mem_image.mpr
      ⟨i, mem_filter.mpr ⟨hi, card_pos.mpr ⟨x, mem_filter.mpr ⟨hxi,hx⟩⟩⟩, rfl⟩), rfl⟩)
  constructor
  · intro hk
    rcases mem_union.mp hk with hk | hk
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨u, hu, v, hv, huv, by simp [paint, show u ∉ b.biUnion (block n) from hu',
          show v ∉ b.biUnion (block n) from hv']⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨hib, hiA⟩ := mem_filter.mp hi
      obtain ⟨x, hx⟩ := card_pos.mp hiA
      obtain ⟨hxi,hxs⟩ := mem_filter.mp hx
      have hxB : x ∈ B := mem_biUnion.mpr ⟨i,hib,hxi⟩
      refine ⟨x,hxs,u,hu,fun h => hu' (h ▸ hxB),?_⟩
      change paint B t x u = _
      simp [paint, hxB, hu', in_block hxi]
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hk
      obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hx,hy,hxy⟩ := (edge_mem _ _ _).mp hei
        obtain ⟨hxi,hxs⟩ := mem_filter.mp hx
        obtain ⟨hyi,hys⟩ := mem_filter.mp hy
        have hxB : x ∈ B := mem_biUnion.mpr ⟨i,hi,hxi⟩
        have hyB : y ∈ B := mem_biUnion.mpr ⟨i,hi,hyi⟩
        refine ⟨x,hxs,y,hys,hxy,?_⟩
        change paint B t x y = _
        simp [paint, hxB, hyB, in_block hxi, in_block hyi]
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    change paint B t x y ∈ _
    unfold paint
    split_ifs with hxb hyb hidx hyb
    · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hxb
      obtain ⟨j,_,hyj⟩ := mem_biUnion.mp hyb
      rw [in_block hxi, in_block hyj] at hidx
      subst j
      exact mem_union_right _ (mem_image.mpr ⟨_, mem_biUnion.mpr
        ⟨i,hi,(edge_mem (A i) x y).mpr ⟨mem_filter.mpr ⟨hxi,hx⟩,
          mem_filter.mpr ⟨hyj,hy⟩, hxy⟩⟩,rfl⟩)
    · exact zero
    · exact spoke x hx hxb
    · exact spoke y hy hyb
    · exact zero


/-- A positive answer forces every tagged sum of triangular numbers
to attain the smaller palette somewhere in the coordinate box. -/
private theorem required {c m : ℕ} (hc : 0 < c) (hp : P c m) : Required c m := by
  intro b t n hn
  let B := b.biUnion (block n)
  let L := pal b t n Set.univ
  have hL : L.card = c := by
    unfold L
    rw [size_pal]
    simpa [size_block] using hn
  let f : L ≃ Fin c := Fintype.equivFinOfCardEq (by simpa using hL)
  let enc : Label → Fin c := fun k => if h : k ∈ L then f ⟨k,h⟩ else ⟨0,hc⟩
  have henc (k) (h : k ∈ L) : enc k = f ⟨k,h⟩ := dif_pos h
  let col : Sym2 ℕ → Fin c :=
    Sym2.lift ⟨fun x y => enc (paint B t x y), fun x y => congrArg enc (paint_symm B t x y)⟩
  have seen (S : Set ℕ) (hs : S.Infinite) :
      colorsOn col S = ↑((pal b t n S).image enc) := by
    ext k
    constructor
    · rintro ⟨x,hx,y,hy,ne,rfl⟩
      exact mem_image.mpr ⟨paint B t x y, (paint_range b t n S hs _).mpr ⟨x,hx,y,hy,ne,rfl⟩,rfl⟩
    · intro hk
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
      obtain ⟨x,hx,y,hy,ne,rfl⟩ := (paint_range b t n S hs _).mp ha
      exact ⟨x,hx,y,hy,ne,rfl⟩
  have full : colorsOn col Set.univ = Set.univ := by
    rw [seen _ Set.infinite_univ]
    apply Set.eq_univ_of_forall
    intro k
    obtain ⟨a,rfl⟩ := f.surjective k
    exact mem_image.mpr ⟨a.val,a.property,henc a.val a.property⟩
  obtain ⟨S,hs,hcard⟩ := hp col full
  have sub : pal b t n S ⊆ L := by
    intro a ha
    obtain ⟨x,_,y,_,ne,he⟩ := (paint_range b t n S hs _).mp ha
    exact (paint_range b t n _ Set.infinite_univ _).mpr ⟨x,trivial,y,trivial,ne,he⟩
  have inj : Set.InjOn enc ↑(pal b t n S) := by
    intro x hx y hy he
    rw [henc x (sub hx), henc y (sub hy)] at he
    exact congrArg Subtype.val (f.injective he)
  rw [seen S hs, Set.ncard_coe_finset, card_image_iff.mpr inj, size_pal] at hcard
  refine ⟨_, ?_, hcard⟩
  intro i _
  exact (card_filter_le _ _).trans_eq (size_block n i)


/-- A palette obtained from one clique, with offset d. -/
private def Single (d k : ℕ) : Prop := ∃ a : ℕ, k = d + a.choose 2

/-- Two cliques with offset d. A zero contribution can use one vertex. -/
private def PairSum (d k : ℕ) : Prop := ∃ a b : ℕ, k = d + (a.choose 2 + b.choose 2)

private lemma positive_rep (a : ℕ) : ∃ u : ℕ, 0 < u ∧ u.choose 2 = a.choose 2 := by
  cases a with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ a => exact ⟨_, Nat.succ_pos a, rfl⟩

@[local simp] private lemma filter_one (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    ({i} : Finset ℕ).filter p = if p i then {i} else ∅ := by
  by_cases h : p i <;> ext x <;> simp [h] <;> grind

private lemma one_test {c m : ℕ} (req : Required c m) (hm : 3 ≤ m)
    (d : ℕ) (hd : d = 1 ∨ d = 2) (hs : Single d c) : Single d m := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨u,hu,heu⟩ := positive_rep a
  have hc : count {0} (fun _ => d-1) (fun _ => u) = c := by
    rw [ha, ← heu]
    rcases hd with rfl | rfl <;> simp [count,hu]
  obtain ⟨x,_,hx⟩ := req _ _ _ hc
  refine ⟨x 0, ?_⟩
  by_cases h : 0 < x 0
  · rcases hd with rfl | rfl <;> simpa [count,h] using hx.symm
  · have h0 := Nat.eq_zero_of_not_pos h
    simp [count,h0] at hx
    omega

private lemma two_test {c m : ℕ} (req : Required c m) (hm : 3 ≤ m)
    (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (hs : PairSum d c) :
    PairSum d m ∨ (d = 3 ∧ Single 2 m) := by
  obtain ⟨a,b,hab⟩ := hs
  obtain ⟨u,hu,heu⟩ := positive_rep a
  obtain ⟨v,hv,hev⟩ := positive_rep b
  let n (i : ℕ) := if i = 0 then u else v
  let t (i : ℕ) := if d = 1 then 0 else if d = 2 then 1 else i+1
  have hc : count {0,1} t n = c := by
    rw [hab, ← heu, ← hev]
    rcases hd with rfl | rfl | rfl <;> simp [count, n, t, hu, hv, filter_insert]
  obtain ⟨x,_,hx⟩ := req _ _ _ hc
  by_cases h : 0 < x 0
  · by_cases j : 0 < x 1
    · left
      refine ⟨x 0,x 1,?_⟩
      rcases hd with rfl | rfl | rfl <;> simpa [count,t,h,j,filter_insert] using hx.symm
    · have h1 := Nat.eq_zero_of_not_pos j
      rcases hd with rfl | rfl | rfl
      · exact Or.inl ⟨x 0,0,by simpa [count,t,h,h1,filter_insert] using hx.symm⟩
      · exact Or.inl ⟨x 0,0,by simpa [count,t,h,h1,filter_insert] using hx.symm⟩
      · exact Or.inr ⟨rfl,x 0,by simpa [count,t,h,h1,filter_insert] using hx.symm⟩
  · have h0 := Nat.eq_zero_of_not_pos h
    by_cases j : 0 < x 1
    · rcases hd with rfl | rfl | rfl
      · exact Or.inl ⟨0,x 1,by simpa [count,t,h0,j,filter_insert] using hx.symm⟩
      · exact Or.inl ⟨0,x 1,by simpa [count,t,h0,j,filter_insert] using hx.symm⟩
      · exact Or.inr ⟨rfl,x 1,by simpa [count,t,h0,j,filter_insert] using hx.symm⟩
    · have h1 := Nat.eq_zero_of_not_pos j
      simp [count,h0,h1,filter_insert] at hx
      omega

private lemma triangle_residue (a : ℕ) :
    a.choose 2 % 9 = 0 ∨ a.choose 2 % 9 = 1 ∨
    a.choose 2 % 9 = 3 ∨ a.choose 2 % 9 = 6 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < 9
    · interval_cases a <;> decide
    obtain ⟨u,rfl⟩ : ∃ u, a = u + 9 := ⟨a-9, by omega⟩
    have step : (u+9).choose 2 = u.choose 2 + 9*u + 36 := by
      simp only [Nat.choose_two_right]
      cases u with
      | zero => decide
      | succ u =>
        rw [show u.succ + 9 - 1 = u + 9 by omega, Nat.succ_sub_one]
        rw [show (u + 1 + 9) * (u + 9) = (u + 1) * u + 18*u + 90 by ring]
        omega
    have h := ih u (by omega)
    omega

private theorem pair_residue {d m : ℕ} (hs : PairSum d m) :
    (m-d) % 9 ≠ 5 ∧ (m-d) % 9 ≠ 8 := by
  obtain ⟨a,b,rfl⟩ := hs
  have h := triangle_residue a
  have k := triangle_residue b
  omega

private lemma separate {m : ℕ} (hm : 3 ≤ m) (h : Single 2 m) : ¬ Single 1 m := by
  obtain ⟨a,ha⟩ := h
  rintro ⟨b,hb⟩
  have high : 2 ≤ a := by
    by_contra! lo
    interval_cases a <;> simp at ha <;> omega
  have lt : a < b := by
    by_contra! le
    have := Nat.choose_le_choose 2 le
    omega
  have hstep : (a+1).choose 2 = a + a.choose 2 := by
    rw [Nat.choose, Nat.choose_one_right]
  have hle : (a+1).choose 2 ≤ b.choose 2 := Nat.choose_le_choose 2 lt
  omega

/-- The two-clique tests for offsets up to r. -/
private def Tests (r c m : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ r → PairSum d c →
    PairSum d m ∧ (m-d) % 9 ≠ 5 ∧ (m-d) % 9 ≠ 8

/-- With one active clique and a nonzero label, the target can be attained.
The palette of the whole graph cannot be one more than a triangular number. -/
def H1 : Prop :=
  ∀ c m : ℕ, 3 ≤ m → m < c → Single 2 m → ¬ Single 1 c →
    Tests 2 c m → Required c m → ¬ P c m

/-- Outside that exceptional family the two-label test also applies at
offset three, since both cliques must remain active. -/
def H2 : Prop :=
  ∀ c m : ℕ, 3 ≤ m → m < c → ¬ Single 2 m → ¬ Single 2 c →
    (Single 1 c → Single 1 m) → Tests 3 c m → Required c m → ¬ P c m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R1.H3 := by
  intro h1 h2 c m hm hmc hp
  have req := required (by omega : 0 < c) hp
  have one := one_test req hm 1 (Or.inl rfl)
  by_cases h : Single 2 m
  · refine h1 c m hm hmc h (fun hc => separate hm h (one hc)) ?_ req hp
    intro d lo hi hs
    have p := (two_test req hm d (by omega) hs).resolve_right (by omega)
    exact ⟨p,pair_residue p⟩
  · refine h2 c m hm hmc h (fun hc => h (one_test req hm 2 (Or.inr rfl) hc)) one ?_ req hp
    intro d lo hi hs
    have p := (two_test req hm d (by omega) hs).resolve_right (fun e => h e.2)
    exact ⟨p,pair_residue p⟩

end OMA.R_opg_exact_colorings_of_graphs_R1_H3_R2
