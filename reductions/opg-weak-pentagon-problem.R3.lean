import OMAStatements.S_opg_weak_pentagon_problem

/-!
# `Fin n` Reduction, Handshaking Parity, Bipartite/`n ≤ 6` Discharges, and Connectedness Split for `opg-weak-pentagon-problem`

Unconditionally proves:
1. **`Fin n` transport**: eliminates the arbitrary finite vertex type `V` via `Fintype.equivFin V`.
2. **Handshaking parity**: every 3-regular graph on `Fin n` has `3 * n = 2 * |E|`, so `Even n`.
3. **Bipartite discharge**: every 2-colorable graph admits a trivial constant 5-edge-coloring
   (since every `G.deleteEdges _` is a subgraph of `G`, hence still 2-colorable).
4. **Small-order discharge (`n ≤ 6`)**: for any nonempty 3-regular triangle-free graph `G`,
   picking a vertex `v₀` and a neighbor `u ∈ N(v₀)`, the two neighborhoods `N(v₀)` and `N(u)`
   are disjoint independent sets of size `3`, forcing `6 ≤ n`; if `n = 6`, they partition `Fin 6`
   into two independent sets, so `G` is bipartite (`K_{3,3}`) and already discharged. Thus every
   remaining non-bipartite cubic triangle-free graph satisfies `8 ≤ n` and `Even n`.

Splits the remaining non-bipartite even-order (`8 ≤ n`) cubic triangle-free graphs cleanly into:
- `H1`: connected graphs (`G.Connected`);
- `H2`: disconnected graphs (`¬ G.Connected`).
-/

namespace OMA.R_opg_weak_pentagon_problem_R3

private lemma no_triangle {n : ℕ} {G : SimpleGraph (Fin n)} (hcf : G.CliqueFree 3)
    {a b c : Fin n} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  have hne1 : a ≠ b := G.ne_of_adj hab
  have hne2 : a ≠ c := G.ne_of_adj hac
  have hne3 : b ≠ c := G.ne_of_adj hbc
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne3]
    · simp [hne1, hne2]
  have hclq : G.IsClique ({a, b, c} : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  exact hcf {a, b, c} ⟨by simpa using hclq, hcard⟩

private lemma even_of_cubic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) : Even n := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, G.degree v = 3 * n := by
    simp [hreg _, mul_comm]
  rw [hsum] at hhand
  exact ⟨G.edgeFinset.card - n, by omega⟩

private lemma colorable_of_le_six {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hcf : G.CliqueFree 3) (hn : n ≤ 6) :
    G.Colorable 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨SimpleGraph.Coloring.mk Fin.elim0 (fun {v} => Fin.elim0 v)⟩
  · let v₀ : Fin n := ⟨0, by omega⟩
    have hdeg0 : (G.neighborFinset v₀).card = 3 := hreg v₀
    have hne0 : (G.neighborFinset v₀).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne0
    have hv0u : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
    have hdeg1 : (G.neighborFinset u).card = 3 := hreg u
    have hdisj : Disjoint (G.neighborFinset v₀) (G.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro w hw0 hw1
      exact no_triangle hcf hv0u ((G.mem_neighborFinset v₀ w).mp hw0)
        ((G.mem_neighborFinset u w).mp hw1)
    have hunion_card : (G.neighborFinset v₀ ∪ G.neighborFinset u).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj, hdeg0, hdeg1]
    have hle_n : 6 ≤ n := by
      have hsub := Finset.card_le_univ (G.neighborFinset v₀ ∪ G.neighborFinset u)
      rw [hunion_card, Fintype.card_fin] at hsub
      exact hsub
    have hn6 : n = 6 := by omega
    have huniv : G.neighborFinset v₀ ∪ G.neighborFinset u = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hunion_card, Fintype.card_fin, hn6])
    refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ G.neighborFinset v₀ then 0 else 1) ?_⟩
    intro x y hxy
    by_cases hx : x ∈ G.neighborFinset v₀ <;> by_cases hy : y ∈ G.neighborFinset v₀
    · exact absurd (no_triangle hcf ((G.mem_neighborFinset v₀ x).mp hx)
        ((G.mem_neighborFinset v₀ y).mp hy) hxy) id
    · simp [hx, hy]
    · simp [hx, hy]
    · have hxu : x ∈ G.neighborFinset u := by
        have hmem : x ∈ G.neighborFinset v₀ ∪ G.neighborFinset u := by rw [huniv]; exact Finset.mem_univ x
        exact (Finset.mem_union.mp hmem).resolve_left hx
      have hyu : y ∈ G.neighborFinset u := by
        have hmem : y ∈ G.neighborFinset v₀ ∪ G.neighborFinset u := by rw [huniv]; exact Finset.mem_univ y
        exact (Finset.mem_union.mp hmem).resolve_left hy
      exact absurd (no_triangle hcf ((G.mem_neighborFinset u x).mp hxu)
        ((G.mem_neighborFinset u y).mp hyu) hxy) id

/-- Connected non-bipartite cubic triangle-free graphs on `Fin n` (`8 ≤ n`, `Even n`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    8 ≤ n → Even n → G.IsRegularOfDegree 3 → G.CliqueFree 3 → ¬ G.Colorable 2 → G.Connected →
      ∃ c : Sym2 (Fin n) → Fin 5, ∀ i : Fin 5, (G.deleteEdges {e | c e = i}).Colorable 2

/-- Disconnected non-bipartite cubic triangle-free graphs on `Fin n` (`8 ≤ n`, `Even n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    8 ≤ n → Even n → G.IsRegularOfDegree 3 → G.CliqueFree 3 → ¬ G.Colorable 2 → ¬ G.Connected →
      ∃ c : Sym2 (Fin n) → Fin 5, ∀ i : Fin 5, (G.deleteEdges {e | c e = i}).Colorable 2

theorem main : H1 → H2 → type_of% @OMA.S_opg_weak_pentagon_problem.main := by
  intro h1 h2 V hV G hG hreg hcf
  classical
  by_cases hbip : G.Colorable 2
  · obtain ⟨col⟩ := hbip
    exact ⟨fun _ => 0, fun _ =>
      ⟨SimpleGraph.Coloring.mk col fun huv => col.valid (SimpleGraph.deleteEdges_le _ huv)⟩⟩
  · let n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let H : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    have hregH : H.IsRegularOfDegree 3 := by
      intro x
      have hcard : (H.neighborFinset x).card = (G.neighborFinset (e.symm x)).card := by
        refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
        · intro y hy
          exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)
        · intro y₁ _ y₂ _ h
          exact e.symm.injective h
        · intro w hw
          refine ⟨e w, (H.mem_neighborFinset _ _).mpr ?_, e.symm_apply_apply w⟩
          simpa [H, e.symm_apply_apply] using (G.mem_neighborFinset _ _).mp hw
      change (H.neighborFinset x).card = 3
      rw [hcard]
      exact hreg (e.symm x)
    have hcfH : H.CliqueFree 3 := by
      intro s hs
      refine hcf (s.map e.symm.toEmbedding) ⟨?_, by simp [hs.2]⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hs.1 ha hb (fun h => hxy (congrArg e.symm h))
    have hnbipH : ¬ H.Colorable 2 := by
      intro ⟨col⟩
      apply hbip
      exact ⟨SimpleGraph.Coloring.mk (fun v => col (e v)) fun {u v} huv =>
        col.valid (by simpa [H, e.symm_apply_apply] using huv)⟩
    have hev : Even n := even_of_cubic H hregH
    have hn8 : 8 ≤ n := by
      by_contra hlt
      have hle6 : n ≤ 6 := by
        obtain ⟨k, hk⟩ := hev
        omega
      exact hnbipH (colorable_of_le_six H hregH hcfH hle6)
    have hexH : ∃ c : Sym2 (Fin n) → Fin 5, ∀ i : Fin 5, (H.deleteEdges {s | c s = i}).Colorable 2 := by
      by_cases hconn : H.Connected
      · exact h1 n H hn8 hev hregH hcfH hnbipH hconn
      · exact h2 n H hn8 hev hregH hcfH hnbipH hconn
    obtain ⟨c, hc⟩ := hexH
    refine ⟨fun s => c (Sym2.map e s), fun i => ?_⟩
    obtain ⟨col⟩ := hc i
    refine ⟨SimpleGraph.Coloring.mk (fun v => col (e v)) fun {u v} huv => ?_⟩
    apply col.valid
    rw [SimpleGraph.deleteEdges_adj] at huv ⊢
    refine ⟨by simpa [H, e.symm_apply_apply] using huv.1, ?_⟩
    intro hmem
    exact huv.2 (by simpa [Sym2.map_mk] using hmem)

end OMA.R_opg_weak_pentagon_problem_R3
