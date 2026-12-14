import OMAStatements.S_wp_gold_partition_conjecture

/-!
# Canonical `Fin n` Transport, Unconditional `n ≤ 2` Discharge, and `n = 3` vs. `4 ≤ n` Split for `wp-gold-partition-conjecture`

Unconditionally proves:
1. **Type transport to `Fin n`**: any finite poset `(α, ≤)` is order-isomorphic to a partial order
   `instP : PartialOrder (Fin (Fintype.card α))` preserving `numExt` identically via `Nat.card_congr`.
2. **`n ≤ 1` vacuous discharge**: subsingleton posets have no incomparable pairs.
3. **`n = 2` unconditional discharge**: the 2-element antichain has `numExt [] = 2` and
   `numExt [p, q] ≤ numExt [p] ≤ 1` for every `p, q ∈ [(0, 1), (1, 0)]`, giving `2 ≥ 1 + 1`.

Splits the surviving `3 ≤ n` posets on `Fin n` cleanly into:
- `H1`: 3-element non-total posets on `Fin 3`;
- `H2`: non-total posets on `Fin n` with `4 ≤ n`.
-/

namespace OMA.R_wp_gold_partition_conjecture_R2

open OMA.S_wp_gold_partition_conjecture

private lemma numExt_transport {α : Type} [Fintype α] [PartialOrder α]
    (e : α ≃ Fin (Fintype.card α))
    (extra : List (Fin (Fintype.card α) × Fin (Fintype.card α))) :
    @numExt (Fin (Fintype.card α)) inferInstance
      (PartialOrder.lift e.symm e.symm.injective) extra =
    numExt α (extra.map fun c => (e.symm c.1, e.symm c.2)) := by
  unfold numExt
  let fc : Fin (Fintype.card (Fin (Fintype.card α))) ≃ Fin (Fintype.card α) :=
    finCongr (Fintype.card_fin (Fintype.card α))
  refine Nat.card_congr
    { toFun := fun ⟨σ, hord, hex⟩ =>
        ⟨e.trans (σ.trans fc),
          fun a b hab => by
            have hlt : @LT.lt (Fin (Fintype.card α))
                (PartialOrder.lift e.symm e.symm.injective).toLT (e a) (e b) := by
              change e.symm (e a) < e.symm (e b)
              simpa using hab
            simpa [fc] using hord (e a) (e b) hlt,
          fun c hc => by
            rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
            simpa [fc] using hex d hd⟩
      invFun := fun ⟨τ, hord, hex⟩ =>
        ⟨e.symm.trans (τ.trans fc.symm),
          fun a b hab => by
            have hlt : e.symm a < e.symm b := hab
            simpa [fc] using hord (e.symm a) (e.symm b) hlt,
          fun c hc => by
            have hmem : (e.symm c.1, e.symm c.2) ∈ extra.map (fun d => (e.symm d.1, e.symm d.2)) :=
              List.mem_map.mpr ⟨c, hc, rfl⟩
            simpa [fc] using hex _ hmem⟩
      left_inv := fun ⟨σ, _, _⟩ => by
        ext x
        simp [fc]
      right_inv := fun ⟨τ, _, _⟩ => by
        ext x
        simp [fc] }

private lemma lt2_eq {x y : ℕ} (h1 : x < y) (h2 : y < 2) : x = 0 ∧ y = 1 := by omega

private lemma two_le_of_ne_lt {n x y : ℕ} (hne : x ≠ y) (hx : x < n) (hy : y < n) : 2 ≤ n := by
  omega

private lemma four_le_of_ne {n : ℕ} (h2 : 2 ≤ n) (hn2 : n ≠ 2) (hn3 : n ≠ 3) : 4 ≤ n := by
  omega

private lemma gold_fin_two (instP : PartialOrder (Fin 2))
    (hinc : ∃ a b : Fin 2, ¬ @LE.le (Fin 2) instP.toLE a b ∧ ¬ @LE.le (Fin 2) instP.toLE b a) :
    ∃ x y u v : Fin 2, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        @numExt (Fin 2) inferInstance instP [] ≥
          @numExt (Fin 2) inferInstance instP [p] + @numExt (Fin 2) inferInstance instP [p, q] := by
  classical
  obtain ⟨a, b, hab, hba⟩ := hinc
  have h01 : ¬ @LE.le (Fin 2) instP.toLE 0 1 ∧ ¬ @LE.le (Fin 2) instP.toLE 1 0 := by
    fin_cases a <;> fin_cases b
    · exact absurd (@le_refl (Fin 2) instP.toPreorder 0) hab
    · exact ⟨hab, hba⟩
    · exact ⟨hba, hab⟩
    · exact absurd (@le_refl (Fin 2) instP.toPreorder 1) hab
  have hno_lt : ∀ i j : Fin 2, ¬ @LT.lt (Fin 2) instP.toLT i j := by
    intro i j hlt
    have hle : @LE.le (Fin 2) instP.toLE i j := @le_of_lt (Fin 2) instP.toPreorder i j hlt
    have hne : i ≠ j := @ne_of_lt (Fin 2) instP.toPreorder i j hlt
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · exact h01.1 hle
    · exact h01.2 hle
    · exact hne rfl
  have hfull : @numExt (Fin 2) inferInstance instP [] = 2 := by
    unfold numExt
    have heq :
        {σ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
          (∀ i j : Fin 2, @LT.lt (Fin 2) instP.toLT i j → σ i < σ j) ∧
          ∀ c ∈ ([] : List (Fin 2 × Fin 2)), σ c.1 < σ c.2} ≃
        (Fin 2 ≃ Fin 2) :=
      { toFun := fun s => s.1.trans (finCongr (Fintype.card_fin 2))
        invFun := fun σ => ⟨σ.trans (finCongr (Fintype.card_fin 2)).symm,
          fun i j hlt => absurd hlt (hno_lt i j), by simp⟩
        left_inv := fun ⟨σ, _, _⟩ => Subtype.ext (Equiv.ext fun i => by simp [finCongr])
        right_inv := fun σ => Equiv.ext fun i => by simp [finCongr] }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_equiv (Equiv.refl (Fin 2)),
      Fintype.card_fin]
    rfl
  have hle_one : ∀ p : Fin 2 × Fin 2, p.1 ≠ p.2 → ∀ extra : List (Fin 2 × Fin 2),
      p ∈ extra → @numExt (Fin 2) inferInstance instP extra ≤ 1 := by
    intro p hpne extra hp
    unfold numExt
    have hsub : Subsingleton {σ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        (∀ i j : Fin 2, @LT.lt (Fin 2) instP.toLT i j → σ i < σ j) ∧
        ∀ c ∈ extra, σ c.1 < σ c.2} := by
      refine ⟨fun ⟨σ₁, _, h₁⟩ ⟨σ₂, _, h₂⟩ => Subtype.ext (Equiv.ext fun i => ?_)⟩
      have hs₁ := h₁ p hp
      have hs₂ := h₂ p hp
      have hi : i = p.1 ∨ i = p.2 := by
        rcases p with ⟨p1, p2⟩
        dsimp at hpne ⊢
        fin_cases p1 <;> fin_cases p2 <;> fin_cases i <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hpne
      have h10 : (σ₁ p.1).val = 0 ∧ (σ₁ p.2).val = 1 :=
        lt2_eq hs₁ (by simpa using (σ₁ p.2).isLt)
      have h20 : (σ₂ p.1).val = 0 ∧ (σ₂ p.2).val = 1 :=
        lt2_eq hs₂ (by simpa using (σ₂ p.2).isLt)
      rcases hi with rfl | rfl
      · exact Fin.ext (h10.1.trans h20.1.symm)
      · exact Fin.ext (h10.2.trans h20.2.symm)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  refine ⟨0, 1, 0, 1, by decide, by decide, fun p hp q _ => ?_⟩
  have hpne : p.1 ≠ p.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have h1 := hle_one p hpne [p] (by simp)
  have h2 := hle_one p hpne [p, q] (by simp)
  rw [hfull]
  exact add_le_add h1 h2

/-- Gold partition conjecture for 3-element non-total posets on `Fin 3`. -/
def H1 : Prop :=
  ∀ (instP : PartialOrder (Fin 3)),
    (∃ a b : Fin 3, ¬ @LE.le (Fin 3) instP.toLE a b ∧ ¬ @LE.le (Fin 3) instP.toLE b a) →
    ∃ x y u v : Fin 3, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        @numExt (Fin 3) inferInstance instP [] ≥
          @numExt (Fin 3) inferInstance instP [p] + @numExt (Fin 3) inferInstance instP [p, q]

/-- Gold partition conjecture for non-total posets on `Fin n` with `4 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (instP : PartialOrder (Fin n)),
    (∃ a b : Fin n, ¬ @LE.le (Fin n) instP.toLE a b ∧ ¬ @LE.le (Fin n) instP.toLE b a) →
    ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        @numExt (Fin n) inferInstance instP [] ≥
          @numExt (Fin n) inferInstance instP [p] + @numExt (Fin n) inferInstance instP [p, q]

theorem main : H1 → H2 → type_of% @OMA.S_wp_gold_partition_conjecture.main := by
  intro h3 h4 α _ _ hinc
  have hfin_all : ∀ (n : ℕ) (instP : PartialOrder (Fin n)),
      (∃ a b : Fin n, ¬ @LE.le (Fin n) instP.toLE a b ∧ ¬ @LE.le (Fin n) instP.toLE b a) →
      ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧
        ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
          @numExt (Fin n) inferInstance instP [] ≥
            @numExt (Fin n) inferInstance instP [p] + @numExt (Fin n) inferInstance instP [p, q] := by
    intro n instP hincN
    have hn2 : 2 ≤ n := by
      obtain ⟨a, b, hab, _⟩ := hincN
      have hne : a.val ≠ b.val := fun h =>
        hab ((Fin.ext h) ▸ @le_refl (Fin n) instP.toPreorder a)
      exact two_le_of_ne_lt hne a.isLt b.isLt
    by_cases h2eq : n = 2
    · subst h2eq
      exact gold_fin_two instP hincN
    · by_cases h3eq : n = 3
      · subst h3eq
        exact h3 instP hincN
      · exact h4 n (four_le_of_ne hn2 h2eq h3eq) instP hincN
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let instP : PartialOrder (Fin (Fintype.card α)) := PartialOrder.lift e.symm e.symm.injective
  have hincFin :
      ∃ a b : Fin (Fintype.card α),
        ¬ @LE.le (Fin (Fintype.card α)) instP.toLE a b ∧
        ¬ @LE.le (Fin (Fintype.card α)) instP.toLE b a := by
    obtain ⟨a, b, hab, hba⟩ := hinc
    refine ⟨e a, e b, ?_, ?_⟩
    · intro hle
      change e.symm (e a) ≤ e.symm (e b) at hle
      simpa using hab (by simpa using hle)
    · intro hle
      change e.symm (e b) ≤ e.symm (e a) at hle
      simpa using hba (by simpa using hle)
  obtain ⟨x, y, u, v, hxy, huv, hbound⟩ := hfin_all (Fintype.card α) instP hincFin
  refine ⟨e.symm x, e.symm y, e.symm u, e.symm v,
    fun h => hxy (e.symm.injective h), fun h => huv (e.symm.injective h), fun p hp q hq => ?_⟩
  have htr0 := numExt_transport e []
  simp only [List.map_nil] at htr0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · have hb := hbound (x, y) (by simp) (u, v) (by simp)
    have h1 := numExt_transport e [(x, y)]
    have h2 := numExt_transport e [(x, y), (u, v)]
    simp only [List.map_cons, List.map_nil] at h1 h2
    rw [← htr0, ← h1, ← h2]
    exact hb
  · have hb := hbound (x, y) (by simp) (v, u) (by simp)
    have h1 := numExt_transport e [(x, y)]
    have h2 := numExt_transport e [(x, y), (v, u)]
    simp only [List.map_cons, List.map_nil] at h1 h2
    rw [← htr0, ← h1, ← h2]
    exact hb
  · have hb := hbound (y, x) (by simp) (u, v) (by simp)
    have h1 := numExt_transport e [(y, x)]
    have h2 := numExt_transport e [(y, x), (u, v)]
    simp only [List.map_cons, List.map_nil] at h1 h2
    rw [← htr0, ← h1, ← h2]
    exact hb
  · have hb := hbound (y, x) (by simp) (v, u) (by simp)
    have h1 := numExt_transport e [(y, x)]
    have h2 := numExt_transport e [(y, x), (v, u)]
    simp only [List.map_cons, List.map_nil] at h1 h2
    rw [← htr0, ← h1, ← h2]
    exact hb

end OMA.R_wp_gold_partition_conjecture_R2
