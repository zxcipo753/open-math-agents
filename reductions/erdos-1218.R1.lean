import OMAStatements.S_erdos_1218

/-!
# Reduction of Erdős Problem 1218 via Canonical Carrier Transport and Cardinal Exponentiation

We reduce `ℵ_{β+1} ↛ (ℵ_β, 4, 4, ...)^3` under GCH into two independent subgoals:

- `H1`: Under the cardinal-exponentiation identity `ℵ_o ^ ℵ_o = ℵ_{o+1}` for all ordinals `o`,
  there exists a colouring on the canonical carrier `(aleph (Order.succ β)).out` avoiding both
  a colour-`0` homogeneous subset of size `ℵ_β` and any colour-`k` (`k ≥ 1`) homogeneous 4-set.
- `H2`: Under GCH (`2 ^ ℵ_o = ℵ_{o+1}`), every aleph satisfies `ℵ_o ^ ℵ_o = ℵ_{o+1}`.
-/

namespace OMA.R_erdos_1218_R1

open OMA.S_erdos_1218 Cardinal Ordinal

/-- Subgoal 1: Existence of the avoiding 3-subset colouring on the canonical carrier
`(aleph (Order.succ β)).out` assuming `ℵ_o ^ ℵ_o = ℵ_{o+1}` for all ordinals `o`. -/
def H1 : Prop :=
  (∀ o : Ordinal.{0}, (aleph o) ^ (aleph o) = aleph (Order.succ o)) →
    ∃ c : Finset (aleph (Order.succ β)).out → ℕ,
      (∀ s : Set (aleph (Order.succ β)).out, #s = aleph β → ¬ Homogeneous c s 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ t : Finset (aleph (Order.succ β)).out,
        t.card = 4 → ¬ Homogeneous c ↑t k)

/-- Subgoal 2: GCH implies `ℵ_o ^ ℵ_o = ℵ_{o+1}` for every ordinal `o`. -/
def H2 : Prop :=
  GCH → ∀ o : Ordinal.{0}, (aleph o) ^ (aleph o) = aleph (Order.succ o)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1218.main := by
  intro h1 h2 hgch V hV
  obtain ⟨c0, h0, hk⟩ := h1 (h2 hgch)
  have heq : #V = #(aleph (Order.succ β)).out := by
    rw [hV, Cardinal.mk_out]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  refine ⟨fun t => c0 (t.map e.toEmbedding), ?_, ?_⟩
  · intro s hs hhom
    refine h0 (e '' s) ?_ ?_
    · rw [Cardinal.mk_image_eq e.injective, hs]
    · intro u hu hcard
      let t := u.map e.symm.toEmbedding
      have ht_sub : (↑t : Set V) ⊆ s := by
        intro x hx
        simp only [t, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx
        rcases hx with ⟨y, hy, rfl⟩
        rcases hu hy with ⟨x', hx', hxy⟩
        simpa [← hxy] using hx'
      have ht_card : t.card = 3 := by
        simp [t, hcard]
      have hmap : t.map e.toEmbedding = u := by
        ext y
        simp [t]
      have hct := hhom t ht_sub ht_card
      simpa [hmap] using hct
  · intro k hk1 t ht hhom
    refine hk k hk1 (t.map e.toEmbedding) (by simp [ht]) ?_
    intro u hu hcard
    let t' := u.map e.symm.toEmbedding
    have ht'_sub : (↑t' : Set V) ⊆ (↑t : Set V) := by
      intro x hx
      simp only [t', Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hy' : y ∈ (↑(t.map e.toEmbedding) : Set _) := hu hy
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hy'
      rcases hy' with ⟨x', hx', hxy⟩
      simpa [← hxy] using hx'
    have ht'_card : t'.card = 3 := by
      simp [t', hcard]
    have hmap : t'.map e.toEmbedding = u := by
      ext y
      simp [t']
    have hct := hhom t' ht'_sub ht'_card
    simpa [hmap] using hct

end OMA.R_erdos_1218_R1
