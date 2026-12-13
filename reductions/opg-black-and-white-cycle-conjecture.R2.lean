import OMAStatements.S_opg_black_and_white_cycle_conjecture

/-!
# Black and White Cycle Conjecture: cubic graphs with a digon or a triangle

Let `G` be a finite nonempty cubic multigraph with a nowhere-zero 4-flow. The conjecture
claims that `G` has a white cycle and no black cycle.

This reduction proves the first half, the existence of a white cycle, unconditionally for
every such `G` that contains a short cycle. Here a short cycle is a digon (two parallel
edges) or a triangle.

**Rerouting.** Let `Q` be a short cycle of `G` and let `a` be an edge of `Q`. Let `ψ` be the
unit circulation around `Q`, and let `φ` be a nowhere-zero 4-flow of `G`. Then
`φ' = φ - φ(a) ψ(a) ψ` is a flow that vanishes on `a`, so it is a flow of `G - a`. It agrees
with `φ` outside `Q`.

Take another edge `d` of `Q`. Let `v` be the common end of `a` and `d`, and let `g` be the
third edge at `v`; `g` is not on `Q`. Conservation of `φ'` at `v` then gives
`|φ'(d)| = |φ(g)|`, which lies in `{1, 2, 3}`. So `φ'` is nowhere zero on `G - a`, and `a` is
white.

Hence every edge of a short cycle is white, and the short cycle itself is a white cycle.

What remains:
* `H1` -- the whole conjecture for cubic graphs without digons and triangles;
* `H2` -- the second half (no black cycle) for cubic graphs that do have a digon or a
  triangle.
-/

namespace OMA.R_opg_black_and_white_cycle_conjecture_R2

open OMA.S_opg_black_and_white_cycle_conjecture

/-- The Black and White Cycle Conjecture for cubic graphs without digons and triangles (a
digon is two distinct edges joining the same two distinct vertices; a triangle is three distinct
edges joining three distinct vertices cyclically). -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Nonempty V →
    (∀ v : V, degIn src tgt Finset.univ v = 3) → HasNZ4Flow src tgt →
    ¬ (
      (∃ (x y : V) (a b : E), x ≠ y ∧ a ≠ b ∧
        ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
        ((src b = x ∧ tgt b = y) ∨ (src b = y ∧ tgt b = x))) ∨
      (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
        ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
        ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z)))) →
      (∃ C : Finset E, IsCycle src tgt C ∧ ∀ e ∈ C, IsWhite src tgt e) ∧
        ¬ ∃ C : Finset E, IsCycle src tgt C ∧ ∀ e ∈ C, ¬ IsWhite src tgt e

/-- The second half of the conjecture (no black cycle) for cubic graphs with a digon or a
triangle. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Nonempty V →
    (∀ v : V, degIn src tgt Finset.univ v = 3) → HasNZ4Flow src tgt →
    (
      (∃ (x y : V) (a b : E), x ≠ y ∧ a ≠ b ∧
        ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
        ((src b = x ∧ tgt b = y) ∨ (src b = y ∧ tgt b = x))) ∨
      (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
        ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
        ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z)))) →
      ¬ ∃ C : Finset E, IsCycle src tgt C ∧ ∀ e ∈ C, ¬ IsWhite src tgt e

section Basic

/-- The multigraph `(V, E, src, tgt)` has a short cycle: a digon (two distinct edges joining
the same two distinct vertices) or a triangle (three distinct edges joining three distinct
vertices cyclically). -/
private def HasShortCycle {V E : Type} (src tgt : E → V) : Prop :=
  (∃ (x y : V) (a b : E), x ≠ y ∧ a ≠ b ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = x ∧ tgt b = y) ∨ (src b = y ∧ tgt b = x))) ∨
  (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
      ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z)))

/-- The number of ends of the edge `e` at the vertex `v` (a loop at `v` counts twice). -/
private def ends {V E : Type} [DecidableEq V] (src tgt : E → V) (e : E) (v : V) : ℕ :=
  (if src e = v then 1 else 0) + (if tgt e = v then 1 else 0)

/-- The net contribution of the edge `e` to the inflow minus the outflow of `f` at `v`. -/
private def term {V E : Type} [DecidableEq V] (src tgt : E → V) (f : E → ℤ) (e : E) (v : V) : ℤ :=
  (if tgt e = v then f e else 0) - (if src e = v then f e else 0)

theorem degIn_eq_sum {V E : Type} [DecidableEq V]
    (src tgt : E → V) (C : Finset E) (v : V) :
    degIn src tgt C v = ∑ e ∈ C, ends src tgt e v := by
  unfold degIn ends
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]

theorem conservative_iff {V E : Type} [DecidableEq V] [Fintype E]
    (src tgt : E → V) (f : E → ℤ) :
    IsConservative src tgt f ↔ ∀ v, ∑ e, term src tgt f e v = 0 := by
  unfold IsConservative term
  refine forall_congr' fun v => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter, sub_eq_zero]

theorem term_of_ends_zero {V E : Type} [DecidableEq V]
    (src tgt : E → V) (f : E → ℤ) (e : E) (v : V)
    (h : ends src tgt e v = 0) : term src tgt f e v = 0 := by
  unfold ends at h
  unfold term
  split_ifs at h ⊢ <;> simp_all

theorem abs_term_of_ends_one {V E : Type} [DecidableEq V]
    (src tgt : E → V) (f : E → ℤ) (e : E) (v : V)
    (h : ends src tgt e v = 1) : |term src tgt f e v| = |f e| := by
  unfold ends at h
  unfold term
  split_ifs at h ⊢ <;> simp_all

theorem term_of_zero {V E : Type} [DecidableEq V]
    (src tgt : E → V) (f : E → ℤ) (e : E) (v : V) (h : f e = 0) :
    term src tgt f e v = 0 := by
  unfold term
  simp [h]

theorem term_sub {V E : Type} [DecidableEq V]
    (src tgt : E → V) (f g : E → ℤ) (k : ℤ) (e : E) (v : V) :
    term src tgt (fun d => f d - k * g d) e v = term src tgt f e v - k * term src tgt g e v := by
  unfold term
  split_ifs <;> ring

/-- At a vertex of a cubic multigraph met once by two distinct edges `a` and `d`, there is
exactly one further edge end, carried by a third edge `g`. -/
theorem third_edge {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (cubic : ∀ v, degIn src tgt Finset.univ v = 3) (v : V)
    (a d : E) (had : a ≠ d) (ha : ends src tgt a v = 1) (hd : ends src tgt d v = 1) :
    ∃ g, g ≠ a ∧ g ≠ d ∧ ends src tgt g v = 1 ∧
      ∀ e, e ≠ a → e ≠ d → e ≠ g → ends src tgt e v = 0 := by
  have h := cubic v
  rw [degIn_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  have hdm : d ∈ (Finset.univ : Finset E).erase a := by simp [Ne.symm had]
  rw [← Finset.add_sum_erase _ _ hdm, ha, hd] at h
  set s := ((Finset.univ : Finset E).erase a).erase d with hs
  have hrest : ∑ e ∈ s, ends src tgt e v = 1 := by omega
  have hne0 : ∑ e ∈ s, ends src tgt e v ≠ 0 := by omega
  obtain ⟨g, hg, hg0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  rw [← Finset.add_sum_erase _ _ hg] at hrest
  have hg1 : ends src tgt g v = 1 := by omega
  have hz : ∑ e ∈ s.erase g, ends src tgt e v = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hz
  have hgs := hg
  simp only [hs, Finset.mem_erase, Finset.mem_univ, and_true] at hgs
  refine ⟨g, hgs.2, hgs.1, hg1, fun e hea hed heg => hz e ?_⟩
  simp [hs, hea, hed, heg]

/-- Local conservation: if a flow `f` vanishes on `a`, and `a`, `d` meet the vertex `v` once,
then `|f d|` equals `|f g|` for the third edge `g` at `v`. -/
theorem local_abs {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (cubic : ∀ v, degIn src tgt Finset.univ v = 3)
    (f : E → ℤ) (hf : IsConservative src tgt f) (v : V) (a d : E) (had : a ≠ d)
    (ha : ends src tgt a v = 1) (hd : ends src tgt d v = 1) (hfa : f a = 0) :
    ∃ g, g ≠ a ∧ g ≠ d ∧ ends src tgt g v = 1 ∧ |f d| = |f g| := by
  obtain ⟨g, hga, hgd, hg1, hrest⟩ := third_edge src tgt cubic v a d had ha hd
  refine ⟨g, hga, hgd, hg1, ?_⟩
  have hc := (conservative_iff src tgt f).mp hf v
  have hsub : ({a, d, g} : Finset E) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun e _ he => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact term_of_ends_zero src tgt f e v (hrest e he.1 he.2.1 he.2.2))] at hc
  have hanot : a ∉ ({d, g} : Finset E) := by simp [had, Ne.symm hga]
  have hdnot : d ∉ ({g} : Finset E) := by simp [Ne.symm hgd]
  rw [Finset.sum_insert hanot, Finset.sum_insert hdnot, Finset.sum_singleton,
    term_of_zero src tgt f a v hfa, zero_add] at hc
  rw [← abs_term_of_ends_one src tgt f d v hd, ← abs_term_of_ends_one src tgt f g v hg1,
    show term src tgt f d v = - term src tgt f g v by linarith, abs_neg]

theorem sum_subtype_ne {E : Type} [Fintype E] [DecidableEq E]
    (a : E) (g : E → ℤ) (hg : g a = 0) :
    ∑ d : {d : E // d ≠ a}, g d.1 = ∑ e, g e := by
  have h := (Equiv.optionSubtypeNe a).sum_comp g
  rw [Fintype.sum_option] at h
  simpa [hg] using h

/-- **Rerouting.** Let `ψ` be a circulation with `ψ a = ±1` such that every other edge `d`
in the support of `ψ` shares with `a` a vertex `v` that no further edge of the support meets.
Then `a` is white. -/
theorem white_of_reroute {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (cubic : ∀ v, degIn src tgt Finset.univ v = 3)
    (φ : E → ℤ) (hnz : ∀ d, 0 < |φ d| ∧ |φ d| < 4) (hc : IsConservative src tgt φ)
    (ψ : E → ℤ) (hψc : IsConservative src tgt ψ) (a : E) (hψa : ψ a * ψ a = 1)
    (hloc : ∀ d, d ≠ a → ψ d ≠ 0 → ∃ v, ends src tgt a v = 1 ∧ ends src tgt d v = 1 ∧
      ∀ e, ψ e ≠ 0 → e ≠ a → e ≠ d → ends src tgt e v = 0) :
    IsWhite src tgt a := by
  set k := φ a * ψ a with hk
  set φ' : E → ℤ := fun e => φ e - k * ψ e with hφ'
  have hφ'a : φ' a = 0 := by
    simp only [hφ', hk]
    rw [mul_assoc, hψa, mul_one, sub_self]
  have hφ'c : IsConservative src tgt φ' := by
    rw [conservative_iff] at hc hψc ⊢
    intro v
    simp only [hφ', term_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hc v, hψc v,
      mul_zero, sub_zero]
  have hbound : ∀ d, d ≠ a → 0 < |φ' d| ∧ |φ' d| < 4 := by
    intro d hda
    by_cases hψd : ψ d = 0
    · simpa [hφ', hψd] using hnz d
    · obtain ⟨v, hav, hdv, hoth⟩ := hloc d hda hψd
      obtain ⟨g, hga, hgd, hg1, habs⟩ :=
        local_abs src tgt cubic φ' hφ'c v a d (Ne.symm hda) hav hdv hφ'a
      have hψg : ψ g = 0 := by
        by_contra hne
        have := hoth g hne hga hgd
        omega
      have : φ' g = φ g := by simp [hφ', hψg]
      rw [habs, this]
      exact hnz g
  refine ⟨fun d => φ' d.1, fun d => hbound d.1 d.2, ?_⟩
  intro v
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [sum_subtype_ne a (fun e => if tgt e = v then φ' e else 0) (by simp [hφ'a]),
    sum_subtype_ne a (fun e => if src e = v then φ' e else 0) (by simp [hφ'a])]
  have := hφ'c v
  rwa [Finset.sum_filter, Finset.sum_filter] at this

/-- The ends of an edge joining two distinct vertices `x` and `y`. -/
theorem ends_of_join {V E : Type} [DecidableEq V]
    (src tgt : E → V) (a : E) (x y : V)
    (h : (src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) (v : V) :
    ends src tgt a v = (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  unfold ends
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> by_cases hx : v = x <;>
    by_cases hy : v = y <;> simp_all [eq_comm]

/-- The contribution at `v` of an edge joining `x` and `y`, carrying the unit circulation
oriented from `x` to `y`. -/
theorem term_of_join {V E : Type} [DecidableEq V]
    (src tgt : E → V) (ψ : E → ℤ) (a : E) (x y : V)
    (h : (src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x))
    (hψ : ψ a = if src a = x then 1 else -1) (v : V) :
    term src tgt ψ a v = (if v = y then 1 else 0) - (if v = x then 1 else 0) := by
  unfold term
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hψ, h1, h2] <;> by_cases hx : v = x <;>
    by_cases hy : v = y <;> simp_all [eq_comm]

/-- Both edges of a digon are white. -/
theorem digon_white {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (cubic : ∀ v, degIn src tgt Finset.univ v = 3)
    (φ : E → ℤ) (hnz : ∀ d, 0 < |φ d| ∧ |φ d| < 4) (hc : IsConservative src tgt φ)
    (x y : V) (a b : E) (hxy : x ≠ y) (hab : a ≠ b)
    (hao : (src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x))
    (hbo : (src b = x ∧ tgt b = y) ∨ (src b = y ∧ tgt b = x)) :
    IsWhite src tgt a := by
  have hbo' : (src b = y ∧ tgt b = x) ∨ (src b = x ∧ tgt b = y) := hbo.symm
  set ψ : E → ℤ := fun e => if e = a then (if src a = x then 1 else -1)
    else if e = b then (if src b = y then 1 else -1) else 0 with hψ
  have hψa : ψ a = if src a = x then 1 else -1 := by simp [hψ]
  have hψb : ψ b = if src b = y then 1 else -1 := by simp [hψ, Ne.symm hab]
  have hψo : ∀ e, e ≠ a → e ≠ b → ψ e = 0 := fun e h1 h2 => by simp [hψ, h1, h2]
  refine white_of_reroute src tgt cubic φ hnz hc ψ ?_ a ?_ ?_
  · rw [conservative_iff]
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun e _ he => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact term_of_zero src tgt ψ e v (hψo e he.1 he.2))]
    rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton,
      term_of_join src tgt ψ a x y hao hψa v,
      term_of_join src tgt ψ b y x hbo' hψb v]
    ring
  · rw [hψa]; split_ifs <;> norm_num
  · intro d hda hψd
    have hdb : d = b := by
      by_contra h
      exact hψd (hψo d hda h)
    subst hdb
    refine ⟨y, ?_, ?_, fun e he hea heb => absurd (hψo e hea heb) he⟩
    · rw [ends_of_join src tgt a x y hao]; simp [Ne.symm hxy]
    · rw [ends_of_join src tgt d x y hbo]; simp [Ne.symm hxy]

/-- Every edge of a triangle is white; this is the edge `a = xy`. -/
theorem triangle_white {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (cubic : ∀ v, degIn src tgt Finset.univ v = 3)
    (φ : E → ℤ) (hnz : ∀ d, 0 < |φ d| ∧ |φ d| < 4) (hc : IsConservative src tgt φ)
    (x y z : V) (a b c : E) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hao : (src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x))
    (hbo : (src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y))
    (hco : (src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z)) :
    IsWhite src tgt a := by
  set ψ : E → ℤ := fun e => if e = a then (if src a = x then 1 else -1)
    else if e = b then (if src b = y then 1 else -1)
    else if e = c then (if src c = z then 1 else -1) else 0 with hψ
  have hψa : ψ a = if src a = x then 1 else -1 := by simp [hψ]
  have hψb : ψ b = if src b = y then 1 else -1 := by simp [hψ, Ne.symm hab]
  have hψc : ψ c = if src c = z then 1 else -1 := by simp [hψ, Ne.symm hac, Ne.symm hbc]
  have hψo : ∀ e, e ≠ a → e ≠ b → e ≠ c → ψ e = 0 := fun e h1 h2 h3 => by
    simp [hψ, h1, h2, h3]
  refine white_of_reroute src tgt cubic φ hnz hc ψ ?_ a ?_ ?_
  · rw [conservative_iff]
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) (fun e _ he => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact term_of_zero src tgt ψ e v (hψo e he.1 he.2.1 he.2.2))]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simpa using hbc),
      Finset.sum_singleton,
      term_of_join src tgt ψ a x y hao hψa v,
      term_of_join src tgt ψ b y z hbo hψb v,
      term_of_join src tgt ψ c z x hco hψc v]
    ring
  · rw [hψa]; split_ifs <;> norm_num
  · intro d hda hψd
    by_cases hdb : d = b
    · subst hdb
      refine ⟨y, ?_, ?_, fun e he hea heb => ?_⟩
      · rw [ends_of_join src tgt a x y hao]; simp [Ne.symm hxy]
      · rw [ends_of_join src tgt d y z hbo]; simp [hyz]
      · by_cases hec : e = c
        · subst hec
          rw [ends_of_join src tgt e z x hco]; simp [hyz, hxy.symm]
        · exact absurd (hψo e hea heb hec) he
    · have hdc : d = c := by
        by_contra h
        exact hψd (hψo d hda hdb h)
      subst hdc
      refine ⟨x, ?_, ?_, fun e he hea hed => ?_⟩
      · rw [ends_of_join src tgt a x y hao]; simp [hxy]
      · rw [ends_of_join src tgt d z x hco]; simp [hxz]
      · by_cases heb : e = b
        · subst heb
          rw [ends_of_join src tgt e y z hbo]; simp [hxy, hxz]
        · exact absurd (hψo e hea heb hed) he

/-- A cubic multigraph with a nowhere-zero 4-flow keeps, inside any nonempty edge set whose
degrees are all even, a cycle. (Same argument as in the merged reduction `R1`.) -/
lemma extractCycle {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (cubic : ∀ v, degIn src tgt Finset.univ v = 3)
    (W : Finset E) (hne : W.Nonempty) (evenW : ∀ v, Even (degIn src tgt W v)) :
    ∃ C ⊆ W, IsCycle src tgt C := by
  classical
  obtain ⟨first, hfirst⟩ := hne
  let graph (D : Finset E) := SimpleGraph.fromRel
    (fun a b => ∃ e ∈ D, src e = a ∧ tgt e = b)
  let r := src first
  let R := (graph W).Reachable r
  let C := W.filter (fun e => R (src e))
  have ends (e : E) (he : e ∈ W) : (graph W).Reachable (src e) (tgt e) := by
    by_cases h : src e = tgt e
    · rw [h]
    · exact SimpleGraph.Adj.reachable (G := graph W) ⟨h, Or.inl ⟨e, he, rfl, rfl⟩⟩
  have same (e : E) (he : e ∈ W) : R (src e) ↔ R (tgt e) :=
    ⟨fun h => h.trans (ends e he), fun h => h.trans (ends e he).symm⟩
  have restrictEnds (port : E → V) (agree : ∀ e ∈ W, R (src e) ↔ R (port e)) (v : V) :
      (C.filter fun e => port e = v) = if R v then W.filter (fun e => port e = v) else ∅ := by
    ext e
    by_cases he : e ∈ W
    · have hh := agree e he
      by_cases hp : port e = v <;> by_cases hv : R v <;> simp [C, he, hp, hh, hv]
    · by_cases hv : R v <;> simp [C, he, hv]
  have degree (v : V) : degIn src tgt C v = if R v then degIn src tgt W v else 0 := by
    unfold degIn
    rw [restrictEnds src (fun _ _ => Iff.rfl), restrictEnds tgt same]
    split <;> simp
  have bounded (port : E → V) (v : V) :
      (W.filter fun e => port e = v).card ≤
        (Finset.univ.filter fun e => port e = v).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ W))
  have liftPath (v : V) (hv : R v) : (graph C).Reachable r v := by
    have path := (SimpleGraph.reachable_iff_reflTransGen (G := graph W) r v).mp hv
    clear hv
    induction path with
    | refl => exact .rfl
    | tail prev step ih =>
      have hu := (SimpleGraph.reachable_iff_reflTransGen (G := graph W) _ _).mpr prev
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      obtain ⟨hne', forward | backward⟩ := step
      · obtain ⟨e, he, hs, ht⟩ := forward
        exact ⟨hne', Or.inl ⟨e, Finset.mem_filter.mpr ⟨he, hs.symm ▸ hu⟩, hs, ht⟩⟩
      · obtain ⟨e, he, hs, ht⟩ := backward
        exact ⟨hne', Or.inr ⟨e, Finset.mem_filter.mpr ⟨he, (same e he).mpr (ht.symm ▸ hu)⟩, hs, ht⟩⟩
  refine ⟨C, Finset.filter_subset .., ⟨first, Finset.mem_filter.mpr ⟨hfirst, .rfl⟩⟩, ?_, ?_⟩
  · intro v
    rw [degree]
    split
    · have bound : degIn src tgt W v ≤ 3 :=
        (Nat.add_le_add (bounded src v) (bounded tgt v)).trans (cubic v).le
      obtain ⟨k, hk⟩ := evenW v
      omega
    · exact Or.inl rfl
  · intro u v hu hv
    have inside (a : V) (ha : 0 < degIn src tgt C a) : R a := by
      by_contra h
      simp [degree, h] at ha
    exact (liftPath u (inside u hu)).symm.trans (liftPath v (inside v hv))


/-- **The white half for short cycles.** A cubic multigraph with a nowhere-zero 4-flow and a
digon or a triangle has a white cycle. -/
theorem white_cycle_of_short {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (cubic : ∀ v, degIn src tgt Finset.univ v = 3)
    (flow : HasNZ4Flow src tgt) (hs : HasShortCycle src tgt) :
    ∃ C : Finset E, IsCycle src tgt C ∧ ∀ e ∈ C, IsWhite src tgt e := by
  obtain ⟨φ, hnz, hc⟩ := flow
  rcases hs with ⟨x, y, a, b, hxy, hab, hao, hbo⟩ |
    ⟨x, y, z, a, b, c, hxy, hyz, hxz, hab, hac, hbc, hao, hbo, hco⟩
  · have wa := digon_white src tgt cubic φ hnz hc x y a b hxy hab hao hbo
    have wb := digon_white src tgt cubic φ hnz hc x y b a hxy (Ne.symm hab) hbo hao
    have heven : ∀ v, Even (degIn src tgt {a, b} v) := by
      intro v
      rw [degIn_eq_sum, Finset.sum_insert (by simpa using hab), Finset.sum_singleton,
        ends_of_join src tgt a x y hao, ends_of_join src tgt b x y hbo]
      exact ⟨_, rfl⟩
    obtain ⟨C, hCW, hC⟩ := extractCycle src tgt cubic {a, b} ⟨a, by simp⟩ heven
    refine ⟨C, hC, fun e he => ?_⟩
    have hmem := hCW he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact wa
    · exact wb
  · have wa := triangle_white src tgt cubic φ hnz hc x y z a b c hxy hyz hxz hab hac hbc
      hao hbo hco
    have wb := triangle_white src tgt cubic φ hnz hc y z x b c a hyz (Ne.symm hxz)
      (Ne.symm hxy) hbc (Ne.symm hab) (Ne.symm hac) hbo hco hao
    have wc := triangle_white src tgt cubic φ hnz hc z x y c a b (Ne.symm hxz) hxy
      (Ne.symm hyz) (Ne.symm hac) (Ne.symm hbc) hab hco hao hbo
    have heven : ∀ v, Even (degIn src tgt {a, b, c} v) := by
      intro v
      rw [degIn_eq_sum, Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_insert (by simpa using hbc), Finset.sum_singleton,
        ends_of_join src tgt a x y hao, ends_of_join src tgt b y z hbo,
        ends_of_join src tgt c z x hco]
      exact ⟨(if v = x then 1 else 0) + (if v = y then 1 else 0) + (if v = z then 1 else 0),
        by ring⟩
    obtain ⟨C, hCW, hC⟩ := extractCycle src tgt cubic {a, b, c} ⟨a, by simp⟩ heven
    refine ⟨C, hC, fun e he => ?_⟩
    have hmem := hCW he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact wa
    · exact wb
    · exact wc

end Basic

theorem main : H1 → H2 → type_of% @OMA.S_opg_black_and_white_cycle_conjecture.main := by
  intro h1 h2 V E _ _ _ _ src tgt hne cubic flow
  by_cases hs : HasShortCycle src tgt
  · exact ⟨white_cycle_of_short src tgt cubic flow hs, h2 V E src tgt hne cubic flow hs⟩
  · exact h1 V E src tgt hne cubic flow hs

end OMA.R_opg_black_and_white_cycle_conjecture_R2
