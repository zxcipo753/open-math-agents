import OMAReductions.R_opg_m_n_cycle_covers_R1_H1_R1

namespace OMA.R_opg_m_n_cycle_covers_R1_H1_R1_H1_R2

open OMA.S_opg_m_n_cycle_covers SimpleGraph Finset

/-!
Fix two binary cycles A and B. The third cycle is forced off their union.
Introduce an auxiliary even set agreeing with the third cycle on A ∩ B
and vanishing on A ∖ B. Its parity will certify all the required cuts at once.

In the dual system give each vertex two bits f and g. Edges belonging to
exactly one cycle preserve f, edges outside A preserve g, and common edges
preserve f + g. The charge tested against f is the boundary of the uncovered
edges. An ordinary covering triple already handles every test in which f
does not change on a common edge.
-/

private abbrev F := ZMod 2

variable {V : Type} [Fintype V] [DecidableEq V]

private def bd (z : Sym2 V → F) (u : V) : F := ∑ v, z s(u,v)

private def mask (S : Finset (Sym2 V)) (z : Sym2 V → F) (e : Sym2 V) : F :=
  if e ∈ S then z e else 0

private lemma twice (x : F) : x + x = 0 := by revert x; decide

private lemma bit (x : F) : x ≠ 0 → x = 1 := by revert x; decide

omit [DecidableEq V] in
private lemma bd_add (x y : Sym2 V → F) : bd (x + y) = bd x + bd y := by
  ext v
  simp [bd, sum_add_distrib]

omit [DecidableEq V] in
private lemma bd_smul (r : F) (x : Sym2 V → F) : bd (r • x) = r • bd x := by
  ext v
  simp [bd, mul_sum]

private def system (E A B : Finset (Sym2 V)) :
    ((Sym2 V → F) × (Sym2 V → F)) →ₗ[F] ((V → F) × (V → F)) where
  toFun p := (bd (mask (A ∪ B) p.1), bd (mask (A ∩ B) p.1 + mask (E \ A) p.2))
  map_add' p q := by
    have ma (S : Finset (Sym2 V)) (x y : Sym2 V → F) :
        mask S (x + y) = mask S x + mask S y := by
      ext e
      by_cases h : e ∈ S <;> simp [mask, h]
    simp only [Prod.fst_add, Prod.snd_add, ma, bd_add, Prod.mk_add_mk]
    abel_nf
  map_smul' r p := by
    have ms (S : Finset (Sym2 V)) (x : Sym2 V → F) :
        mask S (r • x) = r • mask S x := by
      ext e
      by_cases h : e ∈ S <;> simp [mask, h]
    simp [ms, bd_add, bd_smul, smul_add]

private def dot (f x : V → F) : F := ∑ v, f v * x v

private lemma dual (L : ((V → F) × (V → F)) →ₗ[F] F) :
    ∃ f g : V → F, ∀ x y, L (x,y) = dot f x + dot g y := by
  refine ⟨fun v => L (Pi.single v 1, 0), fun v => L (0, Pi.single v 1), ?_⟩
  intro x y
  have expand : (x,y) = (∑ v, x v • (Pi.single v (1 : F), (0 : V → F))) +
      ∑ v, y v • ((0 : V → F), Pi.single v (1 : F)) := by
    ext u <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [expand, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, dot, mul_comm]

private lemma one_edge (f : V → F) (u v : V) (hne : u ≠ v) :
    dot f (bd (Pi.single s(u,v) 1)) = f u + f v := by
  have eval (a b : V) : (Pi.single s(u,v) (1 : F) : Sym2 V → F) s(a,b) =
      (if a = u then (if b = v then 1 else 0) else 0) +
      (if a = v then (if b = u then 1 else 0) else 0) := by
    simp only [Pi.single_apply, Sym2.eq_iff]
    split_ifs <;> grind
  simp [dot, bd, eval, sum_add_distrib, mul_add]

omit [Fintype V] in
private lemma test (S : Finset (Sym2 V)) (e : Sym2 V) :
    mask S (Pi.single e 1) = if e ∈ S then Pi.single e 1 else 0 := by
  ext a
  by_cases h : a = e
  · subst a
    split <;> simp_all [mask]
  · split <;> simp [mask, h]

omit [DecidableEq V] in
private lemma zero_bd : bd (0 : Sym2 V → F) = 0 := by ext; simp [bd]
omit [Fintype V] in
private lemma zero_mask (S : Finset (Sym2 V)) : mask S 0 = 0 := by ext; simp [mask]
omit [DecidableEq V] in
private lemma zero_dot (f : V → F) : dot f 0 = 0 := by simp [dot]

private lemma eq_of_sum {a b : F} (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (twice b).symm)

private lemma separate (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset (Sym2 V)) (q : V → F)
    (hn : (q, 0) ∉ LinearMap.range (system G.edgeFinset A B)) :
    ∃ f g : V → F, dot f q ≠ 0 ∧
      (∀ u v, G.Adj u v → s(u,v) ∉ A → g u = g v) ∧
      ∀ u v, G.Adj u v → s(u,v) ∈ A ∪ B →
        f u + f v = if s(u,v) ∈ A ∩ B then g u + g v else 0 := by
  obtain ⟨L, hL, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨f, g, hfg⟩ := dual L
  have testL (x y : Sym2 V → F) :
      dot f (bd (mask (A ∪ B) x)) +
        dot g (bd (mask (A ∩ B) x + mask (G.edgeFinset \ A) y)) = 0 := by
    rw [← hfg]
    exact hk (LinearMap.mem_range_self _ (x,y))
  rw [hfg, zero_dot, add_zero] at hL
  refine ⟨f, g, hL, ?_, ?_⟩
  · intro u v huv ha
    have he : s(u,v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    apply eq_of_sum
    simpa only [zero_mask, zero_bd, zero_dot, zero_add, test, if_pos (mem_sdiff.mpr ⟨he,ha⟩),
      one_edge g u v huv.ne] using testL 0 (Pi.single s(u,v) 1)
  · intro u v huv hab
    have h := testL (Pi.single s(u,v) 1) 0
    rw [test, if_pos hab, one_edge f u v huv.ne, zero_mask, add_zero, test] at h
    split
    next hmem =>
      rw [if_pos hmem, one_edge g u v huv.ne] at h
      exact eq_of_sum h
    next hmem =>
      rwa [if_neg hmem, zero_bd, zero_dot, add_zero] at h

omit [Fintype V] [DecidableEq V] in
private lemma cancel_pairs (U : Finset V) (t : V → V → F)
    (hs : ∀ u v, t u v = t v u) (hd : ∀ u, t u u = 0) :
    ∑ u ∈ U, ∑ v ∈ U, t u v = 0 := by
  rw [← sum_product U U (fun p => t p.1 p.2)]
  refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,v⟩ _
    exact (congrArg (t u v + ·) (hs v u)).trans (twice _)
  · rintro ⟨u,v⟩ _ h e
    have : v = u := congrArg Prod.fst e
    subst v
    exact h (hd u)
  · rintro ⟨u,v⟩ h
    exact mem_product.mpr (mem_product.mp h).symm

private lemma cut_zero (U : Finset V) (z : Sym2 V → F)
    (hd : ∀ u, z s(u,u) = 0) (hz : bd z = 0) :
    ∑ u ∈ U, ∑ v ∈ univ \ U, z s(u,v) = 0 := by
  have h := cancel_pairs U (fun u v => z s(u,v)) (fun u v => by rw [Sym2.eq_swap]) hd
  rw [← add_zero (∑ u ∈ U, ∑ v ∈ univ \ U, z s(u,v)), ← h, ← sum_add_distrib, h]
  apply sum_eq_zero
  intro u _
  rw [sum_sdiff (subset_univ U)]
  exact congrFun hz u

private lemma even_bd (S : Finset (Sym2 V)) (v : V) :
    Even (univ.filter fun w => s(v,w) ∈ S).card ↔ bd (mask S 1) v = 0 := by
  simp only [bd, mask, Pi.one_apply, sum_boole, even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

private lemma constant_edges {G : SimpleGraph V} (S : Finset (Sym2 V))
    (hs : ∀ e ∈ S, e ∈ G.edgeSet) (f : V → F)
    (hf : ∀ u v, s(u,v) ∈ S → f u = f v) :
    dot f (bd (mask S 1)) = 0 := by
  simp only [dot, bd, mul_sum]
  apply cancel_pairs
  · intro u v
    rw [show s(v,u) = s(u,v) from Sym2.eq_swap]
    by_cases h : s(u,v) ∈ S
    · rw [hf u v h]
    · simp [mask, h]
  · intro u
    have h : s(u,u) ∉ S := fun he => G.loopless.irrefl u (hs _ he)
    simp [mask, h]

private lemma constant_test {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B C : Finset (Sym2 V)} (hc : IsBinaryCycle G C)
    (cover : ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C)
    (f : V → F) (hf : ∀ u v, G.Adj u v → s(u,v) ∈ A ∪ B → f u = f v) :
    dot f (bd (mask (G.edgeFinset \ (A ∪ B)) 1)) = 0 := by
  let z := mask (C ∩ (A ∪ B)) 1
  have splitC : mask (G.edgeFinset \ (A ∪ B)) 1 + z = mask C 1 := by
    ext e
    have he : e ∈ G.edgeFinset ↔ e ∈ G.edgeSet := G.mem_edgeFinset
    have m := hc.1 e
    have n := cover e
    simp only [z, Pi.add_apply, mask, mem_inter, mem_union, mem_sdiff, he]
    split_ifs <;> simp <;> grind
  have hb : bd (mask (G.edgeFinset \ (A ∪ B)) 1) = bd z := by
    ext u
    apply eq_of_sum
    change (bd (mask (G.edgeFinset \ (A ∪ B)) 1) + bd z) u = 0
    rw [← bd_add, splitC]
    exact (even_bd _ _).mp (hc.2 u)
  rw [hb]
  apply constant_edges _ (G := G) (fun e h => hc.1 e (mem_inter.mp h).1)
  intro u v h
  exact hf u v (hc.1 _ (mem_inter.mp h).1) (mem_inter.mp h).2

private lemma charge {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset (Sym2 V)} (ha : IsBinaryCycle G A) (hb : IsBinaryCycle G B)
    (f : V → F) (hf : ∀ u v, s(u,v) ∈ A \ B → f u = f v) :
    dot f (bd (mask (G.edgeFinset \ (A ∪ B)) 1)) = ∑ v, f v * (G.degree v : F) := by
  have hd : (fun v => (G.degree v : F)) = bd (mask G.edgeFinset 1) := by
    ext v
    simp [bd, mask, ← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def]
  have he : mask G.edgeFinset 1 =
      mask (G.edgeFinset \ (A ∪ B)) 1 + mask (A \ B) 1 + mask B 1 := by
    ext e
    have m := ha.1 e
    have n := hb.1 e
    simp only [Pi.add_apply, mask, mem_union, mem_sdiff, G.mem_edgeFinset]
    split_ifs <;> simp <;> grind
  have hB : bd (mask B 1) = 0 := funext fun v => (even_bd _ _).mp (hb.2 v)
  have hz := constant_edges (A \ B) (G := G) (fun e h => ha.1 e (mem_sdiff.mp h).1) f hf
  change _ = dot f (fun v => (G.degree v : F))
  rw [hd, he, bd_add, hB, add_zero, bd_add]
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib] at hz ⊢
  rw [hz, add_zero]

private lemma realize (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset (Sym2 V)) (ha : IsBinaryCycle G A) (hb : IsBinaryCycle G B)
    (hs : (bd (mask (G.edgeFinset \ (A ∪ B)) 1), 0) ∈
      LinearMap.range (system G.edgeFinset A B)) :
    ∃ C : Finset (Sym2 V), IsBinaryCycle G C ∧
      (∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C) ∧
      ∀ U : Finset V,
        (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → s(u,v) ∈ A) →
        Even (∑ u ∈ U, ((univ \ U).filter fun v => s(u,v) ∈ A ∩ B ∩ C).card) := by
  obtain ⟨⟨x,y⟩, hxy⟩ := hs
  let R := G.edgeFinset \ (A ∪ B)
  let z := mask (A ∩ B) x + mask (G.edgeFinset \ A) y
  have hx : bd (mask (A ∪ B) x) = bd (mask R 1) := congrArg Prod.fst hxy
  have hz : bd z = 0 := congrArg Prod.snd hxy
  let C := R ∪ ((A ∪ B).filter fun e => x e ≠ 0)
  have splitC : mask C 1 = mask R 1 + mask (A ∪ B) x := by
    ext e
    by_cases he : e ∈ A ∪ B
    · have hr : e ∉ R := fun h => (mem_sdiff.mp h).2 he
      by_cases h : x e = 0
      · simp [mask, C, he, hr, h]
      · simp [mask, C, he, hr, bit _ h]
    · simp [mask, C, he]
  refine ⟨C, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact G.mem_edgeFinset.mp (mem_sdiff.mp h).1
    · exact (mem_union.mp (mem_filter.mp h).1).elim (ha.1 e) (hb.1 e)
  · intro u
    rw [even_bd, splitC, bd_add, hx, Pi.add_apply, twice]
  · intro e he
    by_cases h : e ∈ A ∪ B
    · exact (mem_union.mp h).imp_right Or.inl
    · exact Or.inr (Or.inr (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr he,h⟩))))
  · intro U hU
    have outside (u v : V) (h : ¬ G.Adj u v) : z s(u,v) = 0 := by
      have hn : s(u,v) ∉ A := fun he => h (ha.1 _ he)
      simp [z, mask, hn, h]
    have hc := cut_zero U z (fun u => outside u u (G.loopless.irrefl u)) hz
    rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum, ← hc]
    apply sum_congr rfl
    intro u hu
    rw [← sum_boole]
    apply sum_congr rfl
    intro v hv
    by_cases he : G.Adj u v
    · have ha' := hU u hu v (mem_sdiff.mp hv).2 he
      have hr : s(u,v) ∉ R := fun h => (mem_sdiff.mp h).2 (mem_union_left _ ha')
      by_cases h : x s(u,v) = 0
      · simp [C, z, mask, ha', hr, h]
      · simp [C, z, mask, ha', hr, bit _ h]
    · have hn : s(u,v) ∉ A := fun h => he (ha.1 _ h)
      simp [outside u v he, hn]

/-- The ordinary binary eight-flow theorem on the bases in question. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    3 ≤ G.maxDegree → (∃ v : V, Odd (G.degree v)) → G.Connected →
    ∃ A B C : Finset (Sym2 V),
      (IsBinaryCycle G A ∧ IsBinaryCycle G B ∧ IsBinaryCycle G C ∧
        ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C)

/-- Selection among ordinary covers. Only test labelings that change both
bits across some common edge. The parity test uses the original degrees
and is independent of which third cycle completes the pair. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → (∃ v : V, Odd (G.degree v)) → G.Connected →
    (∃ A B C : Finset (Sym2 V),
      (IsBinaryCycle G A ∧ IsBinaryCycle G B ∧ IsBinaryCycle G C ∧
        ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C)) →
    ∃ A B C : Finset (Sym2 V),
      (IsBinaryCycle G A ∧ IsBinaryCycle G B ∧ IsBinaryCycle G C ∧
        ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C) ∧
      ∀ f g : V → ZMod 2,
        (∀ u v, G.Adj u v → s(u,v) ∉ A → g u = g v) →
        (∀ u v, G.Adj u v → s(u,v) ∈ A ∪ B →
          f u + f v = if s(u,v) ∈ A ∩ B then g u + g v else 0) →
        (∃ u v, s(u,v) ∈ A ∩ B ∧ f u ≠ f v ∧ g u ≠ g v) →
        ∑ v, f v * (G.degree v : ZMod 2) = 0

theorem main : H1 → H2 → OMA.R_opg_m_n_cycle_covers_R1_H1_R1.H1 := by
  intro h1 h2 V _ _ G _ hbr hdeg hodd hconn
  obtain ⟨A,B,C,⟨ha,hb,hc,cover⟩,check⟩ :=
    h2 V G hdeg hodd hconn (h1 V G hbr hdeg hodd hconn)
  suffices hs : (bd (mask (G.edgeFinset \ (A ∪ B)) 1), 0) ∈
      LinearMap.range (system G.edgeFinset A B) by
    obtain ⟨D,hd,allEdges,cuts⟩ := realize G A B ha hb hs
    exact ⟨A,B,D,ha,hb,hd,allEdges,cuts⟩
  by_contra hn
  obtain ⟨f,g,hq,hg,hfg⟩ := separate G A B _ hn
  have switch : ∃ u v, s(u,v) ∈ A ∩ B ∧ f u ≠ f v ∧ g u ≠ g v := by
    by_contra h
    apply hq
    apply constant_test hc cover
    intro u v huv he
    have step := hfg u v huv he
    by_cases hd : s(u,v) ∈ A ∩ B
    · rw [if_pos hd] at step
      by_contra hne
      apply h ⟨u,v,hd,hne,?_⟩
      intro eq
      rw [eq, twice] at step
      exact hne (eq_of_sum step)
    · rw [if_neg hd] at step
      exact eq_of_sum step
  apply hq
  rw [charge ha hb f]
  · exact check f g hg hfg switch
  · intro u v he
    obtain ⟨hu,hv⟩ := mem_sdiff.mp he
    have step := hfg u v (ha.1 _ hu) (mem_union_left _ hu)
    rw [if_neg (fun h => hv (mem_inter.mp h).2)] at step
    exact eq_of_sum step

end OMA.R_opg_m_n_cycle_covers_R1_H1_R1_H1_R2
