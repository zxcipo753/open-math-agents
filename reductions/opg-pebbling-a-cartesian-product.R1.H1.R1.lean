import OMAReductions.R_opg_pebbling_a_cartesian_product_R1
import Mathlib

/-!
# Complete-factor Graham pebbling: reduction via the odd 2-pebbling property

This file reduces `OMA.R_opg_pebbling_a_cartesian_product_R1.H1` (Graham's pebbling conjecture
when at least one factor is complete, `G₁ = ⊤ ∨ G₂ = ⊤`) by proving unconditionally:

1. `pebblingNumber (⊤ : SimpleGraph V) = Fintype.card V` for every nonempty finite `V`,
   together with `Fintype.card V ≤ pebblingNumber G` and `Solvable G (pebblingNumber G)`
   for every finite connected simple graph `G`.
2. Commutativity `pebblingNumber (G₁ □ G₂) = pebblingNumber (G₂ □ G₁)`, normalizing the
   complete factor to the left (`(⊤ : SimpleGraph V) □ G`).
3. The Chung–Wang complete-factor theorem: if `G` is connected and satisfies the odd 2-pebbling
   property (every distribution `D` with `∑ w, D w + #{w | Odd (D w)} > 2 * pebblingNumber G`
   can place two pebbles on any target `r`), then
   `pebblingNumber ((⊤ : SimpleGraph V) □ G) ≤ Fintype.card V * pebblingNumber G`.
4. Every complete graph `⊤` satisfies the odd 2-pebbling property, unconditionally resolving
   all products of two complete graphs.

This reduces the complete-factor case to connected non-complete graphs `G` failing the odd
2-pebbling property (Lemke-type graphs), split by class into:
* `H1`: Class-0 non-odd-2-pebbling graphs (`pebblingNumber G = Fintype.card W`).
* `H2`: Class-1+ non-odd-2-pebbling graphs (`Fintype.card W < pebblingNumber G`).
-/

namespace OMA.R_opg_pebbling_a_cartesian_product_R1_H1_R1

open OMA.S_opg_pebbling_a_cartesian_product
open scoped BigOperators

private lemma pebbleStep_map {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {D D' : V₁ → ℕ} (h : PebbleStep G₁ D D') :
    PebbleStep G₂ (D ∘ e.symm) (D' ∘ e.symm) := by
  rcases h with ⟨u, v, huv, hdu, rfl⟩
  refine ⟨e u, e v, (e.map_adj_iff).mpr huv, by simpa using hdu, ?_⟩
  ext x
  by_cases hxv : x = e v
  · subst hxv
    simp [Function.update]
  · by_cases hxu : x = e u
    · subst hxu
      simp [Function.update, huv.ne]
    · have h1 : e.symm x ≠ v := fun h => hxv (by simp [← h])
      have h2 : e.symm x ≠ u := fun h => hxu (by simp [← h])
      simp [Function.update, hxv, hxu, h1, h2]

private lemma solvable_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {k : ℕ} (h : Solvable G₁ k) : Solvable G₂ k := by
  intro D hD r
  have hD' : ∑ v : V₁, (D ∘ e) v = k := by
    rw [← hD]
    exact Fintype.sum_equiv e.toEquiv _ D (fun _ => rfl)
  obtain ⟨D', hsteps, hr⟩ := h (D ∘ e) hD' (e.symm r)
  have hsteps' : Relation.ReflTransGen (PebbleStep G₂) ((D ∘ e) ∘ e.symm) (D' ∘ e.symm) := by
    clear hr
    induction hsteps with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (pebbleStep_map e hstep)
  have hcomp : (D ∘ e) ∘ e.symm = D := by
    ext x
    simp
  rw [hcomp] at hsteps'
  exact ⟨D' ∘ e.symm, hsteps', by simpa using hr⟩

private lemma pebblingNumber_eq_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : pebblingNumber G₁ = pebblingNumber G₂ := by
  have hset : {k : ℕ | Solvable G₁ k} = {k : ℕ | Solvable G₂ k} := by
    ext k
    exact ⟨solvable_of_iso e, solvable_of_iso e.symm⟩
  simp only [pebblingNumber, hset]

private lemma pebblingNumber_boxProd_comm {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    pebblingNumber (G₁ □ G₂) = pebblingNumber (G₂ □ G₁) := by
  let e : (G₁ □ G₂) ≃g (G₂ □ G₁) :=
    { toEquiv := Equiv.prodComm V W
      map_rel_iff' := fun {p q} => by
        simp only [Equiv.prodComm_apply, SimpleGraph.boxProd_adj,
          Prod.fst_swap, Prod.snd_swap]
        tauto }
  exact pebblingNumber_eq_of_iso e

private lemma pebbleStep_add {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D₁ D₂ : V → ℕ} (E : V → ℕ) (h : PebbleStep G D₁ D₂) :
    PebbleStep G (fun v => D₁ v + E v) (fun v => D₂ v + E v) := by
  rcases h with ⟨u, v, huv, hdu, rfl⟩
  refine ⟨u, v, huv, by dsimp only; omega, ?_⟩
  ext x
  by_cases hxv : x = v
  · subst hxv
    simp [Function.update]
    omega
  · by_cases hxu : x = u
    · subst hxu
      simp [Function.update, hxv]
      omega
    · simp [Function.update, hxv, hxu]

private lemma pebbleSteps_add {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D₁ D₂ : V → ℕ} (E : V → ℕ) (h : Relation.ReflTransGen (PebbleStep G) D₁ D₂) :
    Relation.ReflTransGen (PebbleStep G) (fun v => D₁ v + E v) (fun v => D₂ v + E v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (pebbleStep_add E hstep)

private lemma exists_sub_dist_sum {V : Type} [Fintype V] [DecidableEq V]
    (D : V → ℕ) {k : ℕ} (hk : k ≤ ∑ v, D v) :
    ∃ D₁ : V → ℕ, (∀ v, D₁ v ≤ D v) ∧ ∑ v, D₁ v = k := by
  generalize hm : ∑ v, D v - k = m
  induction m generalizing D with
  | zero =>
    exact ⟨D, fun _ => le_rfl, by omega⟩
  | succ m ih =>
    have hpos : 0 < ∑ v : V, D v := by omega
    have hex : ∃ v : V, 0 < D v := by
      by_contra h
      push Not at h
      have h0 : ∑ v : V, D v = 0 := Finset.sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (h v))
      omega
    obtain ⟨u, hu⟩ := hex
    let D' : V → ℕ := Function.update D u (D u - 1)
    have hsum' : ∑ v : V, D' v + 1 = ∑ v : V, D v := by
      have h1 : ∑ v : V, D' v = D' u + ∑ v ∈ Finset.univ.erase u, D' v :=
        (Finset.add_sum_erase Finset.univ D' (Finset.mem_univ u)).symm
      have h2 : ∑ v : V, D v = D u + ∑ v ∈ Finset.univ.erase u, D v :=
        (Finset.add_sum_erase Finset.univ D (Finset.mem_univ u)).symm
      have heq : ∑ v ∈ Finset.univ.erase u, D' v = ∑ v ∈ Finset.univ.erase u, D v := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [D', (Finset.mem_erase.mp hx).1]
      have hdu : D' u = D u - 1 := by simp [D']
      omega
    obtain ⟨D₁, hle, hsum₁⟩ := ih D' (by omega) (by omega)
    refine ⟨D₁, fun v => le_trans (hle v) ?_, hsum₁⟩
    by_cases hvu : v = u
    · subst hvu
      simp [D']
    · simp [D', hvu]

private lemma reach_of_solvable_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hs : Solvable G k) (D : V → ℕ) (hk : k ≤ ∑ v, D v) (r : V) :
    ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 1 ≤ D' r := by
  obtain ⟨D₁, hle, hsum⟩ := exists_sub_dist_sum D hk
  obtain ⟨D₁', hsteps, hr⟩ := hs D₁ hsum r
  let E : V → ℕ := fun v => D v - D₁ v
  have hDeq : D = fun v => D₁ v + E v := by
    ext v
    have := hle v
    dsimp only [E]
    omega
  rw [hDeq]
  exact ⟨fun v => D₁' v + E v, pebbleSteps_add E hsteps, by dsimp only; omega⟩

private lemma pebble_transfer_many {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (m : ℕ) (D : V → ℕ) (hm : 2 * m ≤ D u) :
    Relation.ReflTransGen (PebbleStep G) D
      (Function.update (Function.update D u (D u - 2 * m)) v (D v + m)) := by
  induction m generalizing D with
  | zero =>
    have heq : Function.update (Function.update D u (D u - 2 * 0)) v (D v + 0) = D := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [Function.update]
      · by_cases hxu : x = u
        · subst hxu; simp [Function.update, hxv]
        · simp [Function.update, hxv, hxu]
    rw [heq]
  | succ m ih =>
    let D₁ := Function.update (Function.update D u (D u - 2)) v (D v + 1)
    have hstep : PebbleStep G D D₁ := ⟨u, v, huv, by omega, rfl⟩
    have hdu1 : D₁ u = D u - 2 := by simp [D₁, Function.update, huv.ne]
    have hdv1 : D₁ v = D v + 1 := by simp [D₁]
    have hrest := ih D₁ (by omega)
    have heq : Function.update (Function.update D₁ u (D₁ u - 2 * m)) v (D₁ v + m) =
        Function.update (Function.update D u (D u - 2 * (m + 1))) v (D v + (m + 1)) := by
      ext x
      by_cases hxv : x = v
      · subst hxv
        simp [Function.update, hdv1]
        omega
      · by_cases hxu : x = u
        · subst hxu
          simp [Function.update, hxv, hdu1]
          omega
        · simp [D₁, Function.update, hxv, hxu]
    rw [heq] at hrest
    exact Relation.ReflTransGen.head hstep hrest

private lemma reach_along_walk {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u r : V} (p : G.Walk u r) (D : V → ℕ) (hD : 2 ^ p.length ≤ D u) :
    ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 1 ≤ D' r := by
  induction p generalizing D with
  | nil =>
    exact ⟨D, Relation.ReflTransGen.refl, by simpa using hD⟩
  | @cons u w r huv q ih =>
    simp only [SimpleGraph.Walk.length_cons, pow_succ] at hD
    let D₁ := Function.update (Function.update D u (D u - 2 * 2 ^ q.length)) w (D w + 2 ^ q.length)
    have hsteps₁ : Relation.ReflTransGen (PebbleStep G) D D₁ :=
      pebble_transfer_many huv (2 ^ q.length) D (by omega)
    have hDw : 2 ^ q.length ≤ D₁ w := by
      simp [D₁]
    obtain ⟨D₂, hsteps₂, hr⟩ := ih D₁ hDw
    exact ⟨D₂, hsteps₁.trans hsteps₂, hr⟩

private lemma exists_solvable_of_connected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hc : G.Connected) : ∃ k : ℕ, Solvable G k := by
  classical
  have hwalk : ∀ u r : V, ∃ len : ℕ, ∃ p : G.Walk u r, p.length = len := fun u r =>
    let ⟨p⟩ := hc u r
    ⟨p.length, p, rfl⟩
  let len : V → V → ℕ := fun u r => Nat.find (hwalk u r)
  let bound : V → ℕ := fun r => ∑ u : V, 2 ^ len u r
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro D hD r
  have hle : bound r ≤ ∑ u : V, D u := by
    rw [hD]
    exact Finset.le_sup (Finset.mem_univ r)
  have hex : ∃ u : V, 2 ^ len u r ≤ D u := by
    by_contra h
    push Not at h
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hc.nonempty
    have hlt : ∑ u : V, D u < ∑ u : V, 2 ^ len u r :=
      Finset.sum_lt_sum_of_nonempty hne (fun u _ => h u)
    exact not_lt_of_ge hle hlt
  obtain ⟨u, hu⟩ := hex
  obtain ⟨p, hp⟩ := Nat.find_spec (hwalk u r)
  dsimp only [len] at hu
  rw [← hp] at hu
  exact reach_along_walk p D hu

private lemma solvable_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hc : G.Connected) : Solvable G (pebblingNumber G) :=
  Nat.sInf_mem (exists_solvable_of_connected hc)

private lemma card_le_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hc : G.Connected) : Fintype.card V ≤ pebblingNumber G := by
  by_contra hlt
  push Not at hlt
  have hs := solvable_pebblingNumber hc
  let r : V := Classical.choice hc.nonempty
  let D : V → ℕ := fun v => if v = r then 0 else 1
  have hsum : ∑ v : V, D v = Fintype.card V - 1 := by
    have h1 : ∑ v : V, D v = D r + ∑ v ∈ Finset.univ.erase r, D v :=
      (Finset.add_sum_erase Finset.univ D (Finset.mem_univ r)).symm
    have h2 : ∑ v ∈ Finset.univ.erase r, D v = (Finset.univ.erase r).card := by
      calc ∑ v ∈ Finset.univ.erase r, D v
          = ∑ _v ∈ Finset.univ.erase r, 1 := by
            apply Finset.sum_congr rfl
            intro v hv
            simp [D, (Finset.mem_erase.mp hv).1]
        _ = (Finset.univ.erase r).card := by simp
    have h3 : (Finset.univ.erase r).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have hdr : D r = 0 := by simp [D]
    omega
  obtain ⟨D', hsteps, hr⟩ := reach_of_solvable_le hs D (by omega) r
  have hfixed : ∀ D'', Relation.ReflTransGen (PebbleStep G) D D'' → D'' = D := by
    intro D'' hst
    induction hst with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨u, _, _, hdu, _⟩
      rw [ih] at hdu
      simp only [D] at hdu
      split_ifs at hdu <;> omega
  rw [hfixed D' hsteps] at hr
  simp [D] at hr

private lemma pebblingNumber_top {V : Type} [Fintype V] [DecidableEq V]
    (hV : 1 ≤ Fintype.card V) : pebblingNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hc : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  apply le_antisymm
  · apply Nat.sInf_le
    intro D hD r
    by_cases hr : 1 ≤ D r
    · exact ⟨D, Relation.ReflTransGen.refl, hr⟩
    · have hr0 : D r = 0 := by omega
      have hex : ∃ u : V, u ≠ r ∧ 2 ≤ D u := by
        by_contra h
        push Not at h
        have h1 : ∑ v : V, D v = D r + ∑ v ∈ Finset.univ.erase r, D v :=
          (Finset.add_sum_erase Finset.univ D (Finset.mem_univ r)).symm
        have h2 : ∑ v ∈ Finset.univ.erase r, D v ≤ (Finset.univ.erase r).card := by
          calc ∑ v ∈ Finset.univ.erase r, D v
              ≤ ∑ _v ∈ Finset.univ.erase r, 1 := by
                apply Finset.sum_le_sum
                intro u hu
                have := h u (Finset.mem_erase.mp hu).1
                omega
            _ = (Finset.univ.erase r).card := by simp
        have h3 : (Finset.univ.erase r).card = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
        omega
      obtain ⟨u, hur, hdu⟩ := hex
      let D' := Function.update (Function.update D u (D u - 2)) r (D r + 1)
      refine ⟨D', Relation.ReflTransGen.single ⟨u, r, hur, hdu, rfl⟩, ?_⟩
      simp [D']
  · exact card_le_pebblingNumber hc

private lemma lift_slice_step {V W : Type} [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (v₀ : V)
    (D : V × W → ℕ) {d' : W → ℕ}
    (hstep : PebbleStep G₂ (fun w => D (v₀, w)) d') :
    PebbleStep (G₁ □ G₂) D (fun p => if p.1 = v₀ then d' p.2 else D p) := by
  rcases hstep with ⟨u, w, huw, hdu, rfl⟩
  refine ⟨(v₀, u), (v₀, w), SimpleGraph.boxProd_adj.mpr (Or.inr ⟨huw, rfl⟩), hdu, ?_⟩
  ext ⟨v, x⟩
  by_cases hv : v = v₀
  · subst hv
    by_cases hxw : x = w
    · subst hxw
      simp [Function.update]
    · by_cases hxu : x = u
      · subst hxu
        simp [Function.update, hxw]
      · simp [Function.update, hxw, hxu]
  · have h1 : (v, x) ≠ (v₀, w) := fun h => hv (congrArg Prod.fst h)
    have h2 : (v, x) ≠ (v₀, u) := fun h => hv (congrArg Prod.fst h)
    simp [Function.update, hv, h1, h2]

private lemma lift_slice_steps {V W : Type} [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (v₀ : V)
    (D : V × W → ℕ) {d' : W → ℕ}
    (hsteps : Relation.ReflTransGen (PebbleStep G₂) (fun w => D (v₀, w)) d') :
    Relation.ReflTransGen (PebbleStep (G₁ □ G₂)) D
      (fun p => if p.1 = v₀ then d' p.2 else D p) := by
  generalize hd0 : (fun w => D (v₀, w)) = d₀ at hsteps
  induction hsteps with
  | refl =>
    have heq : (fun p : V × W => if p.1 = v₀ then d₀ p.2 else D p) = D := by
      ext ⟨v, x⟩
      by_cases hv : v = v₀
      · subst hv; simp [← hd0]
      · simp [hv]
    rw [heq]
  | @tail d₁ d₂ _ hstep ih =>
    let D₁ : V × W → ℕ := fun p => if p.1 = v₀ then d₁ p.2 else D p
    have hD₁_slice : (fun w => D₁ (v₀, w)) = d₁ := by
      ext w; simp [D₁]
    have hstep' : PebbleStep (G₁ □ G₂) D₁ (fun p => if p.1 = v₀ then d₂ p.2 else D₁ p) := by
      apply lift_slice_step v₀ D₁
      rw [hD₁_slice]
      exact hstep
    have heq : (fun p : V × W => if p.1 = v₀ then d₂ p.2 else D₁ p) =
        (fun p : V × W => if p.1 = v₀ then d₂ p.2 else D p) := by
      ext ⟨v, x⟩
      by_cases hv : v = v₀ <;> simp [D₁, hv]
    rw [heq] at hstep'
    exact Relation.ReflTransGen.tail ih hstep'

private lemma push_cross_finset {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph W) (v₀ : V) (S : Finset (V × W)) (hS : ∀ p ∈ S, p.1 ≠ v₀)
    (D : V × W → ℕ) :
    ∃ D' : V × W → ℕ,
      Relation.ReflTransGen (PebbleStep ((⊤ : SimpleGraph V) □ G)) D D' ∧
      (∀ w : W, D' (v₀, w) = D (v₀, w) + ∑ p ∈ S.filter (fun p => p.2 = w), D p / 2) ∧
      (∀ p : V × W, p.1 ≠ v₀ → p ∉ S → D' p = D p) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨D, Relation.ReflTransGen.refl, fun _ => by simp, fun _ _ _ => rfl⟩
  | @insert q S hq ih =>
    have hS' : ∀ p ∈ S, p.1 ≠ v₀ := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hq_ne : q.1 ≠ v₀ := hS q (Finset.mem_insert_self q S)
    obtain ⟨D₁, hsteps₁, hv₀, hother⟩ := ih hS'
    have hDq : D₁ q = D q := hother q hq_ne hq
    have hadj : ((⊤ : SimpleGraph V) □ G).Adj q (v₀, q.2) := Or.inl ⟨hq_ne, rfl⟩
    let D₂ := Function.update (Function.update D₁ q (D₁ q - 2 * (D q / 2))) (v₀, q.2)
      (D₁ (v₀, q.2) + D q / 2)
    have hsteps₂ : Relation.ReflTransGen (PebbleStep ((⊤ : SimpleGraph V) □ G)) D₁ D₂ :=
      pebble_transfer_many hadj (D q / 2) D₁ (by omega)
    refine ⟨D₂, hsteps₁.trans hsteps₂, ?_, ?_⟩
    · intro w
      rw [Finset.filter_insert]
      by_cases hqw : q.2 = w
      · subst hqw
        have hq_not_mem : q ∉ S.filter (fun p => p.2 = q.2) := by
          simp [hq]
        rw [if_pos rfl, Finset.sum_insert hq_not_mem]
        have hD2 : D₂ (v₀, q.2) = D₁ (v₀, q.2) + D q / 2 := by
          simp [D₂]
        rw [hD2, hv₀ q.2]
        omega
      · rw [if_neg hqw]
        have hne1 : (v₀, w) ≠ (v₀, q.2) := fun h => hqw (congrArg Prod.snd h).symm
        have hne2 : (v₀, w) ≠ q := fun h => hq_ne (congrArg Prod.fst h).symm
        have hD2 : D₂ (v₀, w) = D₁ (v₀, w) := by
          simp [D₂, Function.update, hne1, hne2]
        rw [hD2, hv₀ w]
    · intro p hp1 hpnot
      have hpq : p ≠ q := fun h => hpnot (h ▸ Finset.mem_insert_self q S)
      have hpS : p ∉ S := fun h => hpnot (Finset.mem_insert_of_mem h)
      have hpv0 : p ≠ (v₀, q.2) := fun h => hp1 (congrArg Prod.fst h)
      have hD2 : D₂ p = D₁ p := by
        simp [D₂, Function.update, hpv0, hpq]
      rw [hD2, hother p hp1 hpS]

private lemma odd_two_div_sum {W : Type} [Fintype W] (f : W → ℕ) :
    2 * (∑ w : W, f w / 2) + (Finset.univ.filter (fun w => Odd (f w))).card = ∑ w : W, f w := by
  rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases ho : Odd (f w)
  · rw [if_pos ho]
    rcases ho with ⟨k, hk⟩
    omega
  · rw [if_neg ho]
    have he : Even (f w) := Nat.not_odd_iff_even.mp ho
    rcases he with ⟨k, hk⟩
    omega

private lemma complete_boxProd_of_oddTwoPebbling
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hc : G.Connected) (hV : 2 ≤ Fintype.card V)
    (hodd : ∀ (D : W → ℕ) (r : W),
      2 * pebblingNumber G < ∑ w, D w + (Finset.univ.filter (fun w => Odd (D w))).card →
      ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 2 ≤ D' r) :
    pebblingNumber ((⊤ : SimpleGraph V) □ G) ≤ Fintype.card V * pebblingNumber G := by
  apply Nat.sInf_le
  intro D hD ⟨v₀, r⟩
  let p := pebblingNumber G
  let c : V → ℕ := fun v => ∑ w : W, D (v, w)
  let q : V → ℕ := fun v => (Finset.univ.filter (fun w : W => Odd (D (v, w)))).card
  have hsum_c : ∑ v : V, c v = Fintype.card V * p := by
    have hprod : ∑ x : V × W, D x = ∑ v : V, ∑ w : W, D (v, w) := Fintype.sum_prod_type D
    rw [← hprod]
    exact hD
  by_cases hv0 : p ≤ c v₀
  · obtain ⟨d', hsteps, hr⟩ :=
      reach_of_solvable_le (solvable_pebblingNumber hc) (fun w => D (v₀, w)) hv0 r
    refine ⟨fun x => if x.1 = v₀ then d' x.2 else D x, lift_slice_steps v₀ D hsteps, ?_⟩
    simpa using hr
  · by_cases hex : ∃ v ∈ Finset.univ.erase v₀, 2 * p < c v + q v
    · obtain ⟨v, hv_mem, hgt⟩ := hex
      have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv_mem).1
      obtain ⟨d', hsteps, hr2⟩ := hodd (fun w => D (v, w)) r hgt
      let D₁ : V × W → ℕ := fun x => if x.1 = v then d' x.2 else D x
      have hlift : Relation.ReflTransGen (PebbleStep ((⊤ : SimpleGraph V) □ G)) D D₁ :=
        lift_slice_steps v D hsteps
      have hD1vr : 2 ≤ D₁ (v, r) := by simpa [D₁] using hr2
      have hadj : ((⊤ : SimpleGraph V) □ G).Adj (v, r) (v₀, r) := Or.inl ⟨hv_ne, rfl⟩
      let D₂ := Function.update (Function.update D₁ (v, r) (D₁ (v, r) - 2)) (v₀, r) (D₁ (v₀, r) + 1)
      refine ⟨D₂, Relation.ReflTransGen.tail hlift ⟨(v, r), (v₀, r), hadj, hD1vr, rfl⟩, ?_⟩
      simp [D₂]
    · push Not at hv0 hex
      let S : Finset (V × W) := (Finset.univ.erase v₀) ×ˢ Finset.univ
      have hS : ∀ x ∈ S, x.1 ≠ v₀ := fun x hx =>
        (Finset.mem_erase.mp (Finset.mem_product.mp hx).1).1
      obtain ⟨D₁, hsteps₁, hD1_v0, _⟩ := push_cross_finset G v₀ S hS D
      have hslice_sum : ∑ w : W, D₁ (v₀, w) =
          c v₀ + ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2 := by
        have hstep1 : ∑ w : W, D₁ (v₀, w) =
            ∑ w : W, (D (v₀, w) + ∑ x ∈ S.filter (fun x => x.2 = w), D x / 2) :=
          Finset.sum_congr rfl (fun w _ => hD1_v0 w)
        rw [hstep1, Finset.sum_add_distrib]
        congr 1
        have hinner : ∀ w : W,
            ∑ x ∈ S.filter (fun x => x.2 = w), D x / 2 =
              ∑ v ∈ Finset.univ.erase v₀, D (v, w) / 2 := by
          intro w
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x hx
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            exact Prod.ext heq (h1.trans h2.symm)
          · intro v hv
            refine ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ w⟩, rfl⟩, rfl⟩
          · intro x hx
            have h2 := (Finset.mem_filter.mp hx).2
            cases x with
            | mk xv xw =>
              dsimp only at h2 ⊢
              subst h2
              rfl
        calc ∑ w : W, ∑ x ∈ S.filter (fun x => x.2 = w), D x / 2
            = ∑ w : W, ∑ v ∈ Finset.univ.erase v₀, D (v, w) / 2 :=
              Finset.sum_congr rfl (fun w _ => hinner w)
          _ = ∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2 := Finset.sum_comm
      have hparity :
          2 * (∑ v ∈ Finset.univ.erase v₀, ∑ w : W, D (v, w) / 2) +
            ∑ v ∈ Finset.univ.erase v₀, q v = ∑ v ∈ Finset.univ.erase v₀, c v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        exact odd_two_div_sum (fun w => D (v, w))
      have hsum_split : c v₀ + ∑ v ∈ Finset.univ.erase v₀, c v = Fintype.card V * p := by
        rw [Finset.add_sum_erase Finset.univ c (Finset.mem_univ v₀)]
        exact hsum_c
      have hbound_cq :
          ∑ v ∈ Finset.univ.erase v₀, c v + ∑ v ∈ Finset.univ.erase v₀, q v ≤
            (Fintype.card V - 1) * (2 * p) := by
        calc ∑ v ∈ Finset.univ.erase v₀, c v + ∑ v ∈ Finset.univ.erase v₀, q v
            = ∑ v ∈ Finset.univ.erase v₀, (c v + q v) := (Finset.sum_add_distrib).symm
          _ ≤ ∑ _v ∈ Finset.univ.erase v₀, (2 * p) := Finset.sum_le_sum (fun v hv => hex v hv)
          _ = (Finset.univ.erase v₀).card * (2 * p) := by simp
          _ = (Fintype.card V - 1) * (2 * p) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      have hcard_mul : (Fintype.card V - 1) * (2 * p) + 2 * p = 2 * (Fintype.card V * p) := by
        have h1 : Fintype.card V - 1 + 1 = Fintype.card V := by omega
        calc (Fintype.card V - 1) * (2 * p) + 2 * p
            = (Fintype.card V - 1 + 1) * (2 * p) := by ring
          _ = Fintype.card V * (2 * p) := by rw [h1]
          _ = 2 * (Fintype.card V * p) := by ring
      have hp_le : p ≤ ∑ w : W, D₁ (v₀, w) := by omega
      obtain ⟨d', hsteps₂, hr⟩ :=
        reach_of_solvable_le (solvable_pebblingNumber hc) (fun w => D₁ (v₀, w)) hp_le r
      refine ⟨fun x => if x.1 = v₀ then d' x.2 else D₁ x,
        hsteps₁.trans (lift_slice_steps v₀ D₁ hsteps₂), ?_⟩
      simpa using hr

private lemma hasOddTwoPebbling_top {W : Type} [Fintype W] [DecidableEq W]
    (hW : 2 ≤ Fintype.card W) :
    ∀ (D : W → ℕ) (r : W),
      2 * pebblingNumber (⊤ : SimpleGraph W) <
        ∑ w, D w + (Finset.univ.filter (fun w => Odd (D w))).card →
      ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep (⊤ : SimpleGraph W)) D D' ∧ 2 ≤ D' r := by
  rw [pebblingNumber_top (by omega)]
  intro D r hgt
  have hsum_rew : ∑ w : W, D w + (Finset.univ.filter (fun w => Odd (D w))).card =
      ∑ w : W, (D w + if Odd (D w) then 1 else 0) := by
    rw [Finset.card_filter, Finset.sum_add_distrib]
  rw [hsum_rew] at hgt
  by_cases hr2 : 2 ≤ D r
  · exact ⟨D, Relation.ReflTransGen.refl, hr2⟩
  · by_cases hr1 : D r = 1
    · have hex : ∃ u : W, u ≠ r ∧ 2 ≤ D u := by
        by_contra h
        push Not at h
        have hle : ∑ w : W, (D w + if Odd (D w) then 1 else 0) ≤ 2 * Fintype.card W := by
          calc ∑ w : W, (D w + if Odd (D w) then 1 else 0)
              ≤ ∑ _w : W, 2 := by
                apply Finset.sum_le_sum
                intro w _
                by_cases hwr : w = r
                · subst hwr; split_ifs <;> omega
                · have := h w hwr; split_ifs <;> omega
            _ = 2 * Fintype.card W := by simp [mul_comm]
        omega
      obtain ⟨u, hur, hdu⟩ := hex
      let D' := Function.update (Function.update D u (D u - 2)) r (D r + 1)
      refine ⟨D', Relation.ReflTransGen.single ⟨u, r, hur, hdu, rfl⟩, ?_⟩
      simp [D', hr1]
    · have hr0 : D r = 0 := by omega
      by_cases hex4 : ∃ u : W, u ≠ r ∧ 4 ≤ D u
      · obtain ⟨u, hur, hdu⟩ := hex4
        let D' := Function.update (Function.update D u (D u - 2 * 2)) r (D r + 2)
        refine ⟨D', pebble_transfer_many (G := (⊤ : SimpleGraph W)) hur 2 D (by omega), ?_⟩
        simp [D']
      · by_cases hex22 : ∃ u₁ u₂ : W, u₁ ≠ r ∧ u₂ ≠ r ∧ u₁ ≠ u₂ ∧ 2 ≤ D u₁ ∧ 2 ≤ D u₂
        · obtain ⟨u₁, u₂, hu₁r, hu₂r, hu₁₂, hdu₁, hdu₂⟩ := hex22
          let D₁ := Function.update (Function.update D u₁ (D u₁ - 2)) r (D r + 1)
          have hstep₁ : PebbleStep (⊤ : SimpleGraph W) D D₁ := ⟨u₁, r, hu₁r, hdu₁, rfl⟩
          have hD1u2 : D₁ u₂ = D u₂ := by simp [D₁, Function.update, hu₂r, hu₁₂.symm]
          have hD1r : D₁ r = D r + 1 := by simp [D₁]
          let D₂ := Function.update (Function.update D₁ u₂ (D₁ u₂ - 2)) r (D₁ r + 1)
          have hstep₂ : PebbleStep (⊤ : SimpleGraph W) D₁ D₂ := ⟨u₂, r, hu₂r, by omega, rfl⟩
          refine ⟨D₂, Relation.ReflTransGen.head hstep₁ (Relation.ReflTransGen.single hstep₂), ?_⟩
          simp [D₂, hD1r]
        · push Not at hex4 hex22
          exfalso
          by_cases hex2 : ∃ u₀ : W, u₀ ≠ r ∧ 2 ≤ D u₀
          · obtain ⟨u₀, hu₀r, hdu₀⟩ := hex2
            have hdu₀_lt : D u₀ < 4 := hex4 u₀ hu₀r
            have hterm_r : (D r + if Odd (D r) then 1 else 0) = 0 := by
              simp [hr0]
            have hterm_u0 : (D u₀ + if Odd (D u₀) then 1 else 0) ≤ 4 := by
              split_ifs <;> omega
            have hrest_le :
                ∑ w ∈ (Finset.univ.erase r).erase u₀, (D w + if Odd (D w) then 1 else 0) ≤
                  2 * (Fintype.card W - 2) := by
              have hcard : ((Finset.univ.erase r).erase u₀).card = Fintype.card W - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₀r, Finset.mem_univ u₀⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
                omega
              calc ∑ w ∈ (Finset.univ.erase r).erase u₀, (D w + if Odd (D w) then 1 else 0)
                  ≤ ∑ _w ∈ (Finset.univ.erase r).erase u₀, 2 := by
                    apply Finset.sum_le_sum
                    intro w hw
                    have hwu0 : w ≠ u₀ := (Finset.mem_erase.mp hw).1
                    have hwr : w ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                    have hdw : D w < 2 := hex22 u₀ w hu₀r hwr hwu0.symm hdu₀
                    split_ifs <;> omega
                _ = 2 * ((Finset.univ.erase r).erase u₀).card := by simp [mul_comm]
                _ = 2 * (Fintype.card W - 2) := by rw [hcard]
            have hsplit : ∑ w : W, (D w + if Odd (D w) then 1 else 0) =
                (D r + if Odd (D r) then 1 else 0) +
                (D u₀ + if Odd (D u₀) then 1 else 0) +
                ∑ w ∈ (Finset.univ.erase r).erase u₀, (D w + if Odd (D w) then 1 else 0) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
              rw [← Finset.add_sum_erase (Finset.univ.erase r) _
                (Finset.mem_erase.mpr ⟨hu₀r, Finset.mem_univ u₀⟩)]
              omega
            omega
          · push Not at hex2
            have hle : ∑ w : W, (D w + if Odd (D w) then 1 else 0) ≤ 2 * Fintype.card W := by
              calc ∑ w : W, (D w + if Odd (D w) then 1 else 0)
                  ≤ ∑ _w : W, 2 := by
                    apply Finset.sum_le_sum
                    intro w _
                    by_cases hwr : w = r
                    · subst hwr; split_ifs <;> omega
                    · have := hex2 w hwr; split_ifs <;> omega
                _ = 2 * Fintype.card W := by simp [mul_comm]
            omega

/-- Class-0 non-odd-2-pebbling remainder for complete-factor Cartesian products. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W),
    G.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W → G ≠ ⊤ →
    pebblingNumber G = Fintype.card W →
    (¬ ∀ (D : W → ℕ) (r : W),
      2 * pebblingNumber G < ∑ w, D w + (Finset.univ.filter (fun w => Odd (D w))).card →
      ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 2 ≤ D' r) →
    pebblingNumber ((⊤ : SimpleGraph V) □ G) ≤ Fintype.card V * pebblingNumber G

/-- Class-1+ non-odd-2-pebbling remainder for complete-factor Cartesian products. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W),
    G.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W → G ≠ ⊤ →
    Fintype.card W < pebblingNumber G →
    (¬ ∀ (D : W → ℕ) (r : W),
      2 * pebblingNumber G < ∑ w, D w + (Finset.univ.filter (fun w => Odd (D w))).card →
      ∃ D' : W → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 2 ≤ D' r) →
    pebblingNumber ((⊤ : SimpleGraph V) □ G) ≤ Fintype.card V * pebblingNumber G

theorem main : H1 → H2 → OMA.R_opg_pebbling_a_cartesian_product_R1.H1 := by
  intro h1 h2 V W _ _ _ _ G₁ G₂ hc₁ hc₂ hV hW htop
  have hleft : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (G : SimpleGraph B), G.Connected → 2 ≤ Fintype.card A → 2 ≤ Fintype.card B →
      pebblingNumber ((⊤ : SimpleGraph A) □ G) ≤
        pebblingNumber (⊤ : SimpleGraph A) * pebblingNumber G := by
    intro A B _ _ _ _ G hc hA hB
    rw [pebblingNumber_top (by omega)]
    by_cases hodd : ∀ (D : B → ℕ) (r : B),
        2 * pebblingNumber G < ∑ w, D w + (Finset.univ.filter (fun w => Odd (D w))).card →
        ∃ D' : B → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 2 ≤ D' r
    · exact complete_boxProd_of_oddTwoPebbling G hc hA hodd
    · have hne_top : G ≠ ⊤ := by
        rintro rfl
        exact hodd (hasOddTwoPebbling_top hB)
      have hcard_le : Fintype.card B ≤ pebblingNumber G := card_le_pebblingNumber hc
      rcases eq_or_lt_of_le hcard_le with heq | hlt
      · exact h1 A B G hc hA hB hne_top heq.symm hodd
      · exact h2 A B G hc hA hB hne_top hlt hodd
  rcases htop with rfl | rfl
  · exact hleft G₂ hc₂ hV hW
  · rw [pebblingNumber_boxProd_comm, Nat.mul_comm]
    exact hleft G₁ hc₁ hW hV

end OMA.R_opg_pebbling_a_cartesian_product_R1_H1_R1
