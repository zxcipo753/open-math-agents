import OMAStatements.S_opg_the_crossing_number_of_the_complete_bipartite_graph

/-!
# Symmetry, Exact `m ≤ 1` Base Cases, and Upper / Small-`m` / Open Lower Split for Zarankiewicz (`R2`)

Unconditionally proves:
1. Symmetry `crK m n = crK n m` by reversing each edge arc `t ↦ 1 - t` and swapping bipartition parts.
2. Exact base cases `m ≤ 1 → crK m n = 0` via an explicit straight-line star drawing where every
   pair of edges is adjacent, hence `crossings = 0`.

Reduces Zarankiewicz's conjecture `crK m n = ⌊m/2⌋ ⌊(m-1)/2⌋ ⌊n/2⌋ ⌊(n-1)/2⌋` to `2 ≤ m ≤ n`,
split into:
- `H1`: upper bound (`crK m n ≤ Z(m, n)`) for `2 ≤ m ≤ n`,
- `H2`: lower bound (`Z(m, n) ≤ crK m n`) for `2 ≤ m ≤ 6` and `m ≤ n`,
- `H3`: lower bound (`Z(m, n) ≤ crK m n`) for `7 ≤ m ≤ n`.
-/

namespace OMA.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R2

open OMA.S_opg_the_crossing_number_of_the_complete_bipartite_graph
open scoped unitInterval

private noncomputable def pt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

private lemma pt_apply0 (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt_apply1 (x y : ℝ) : pt x y 1 = y := rfl

private lemma pt_injective {x₁ y₁ x₂ y₂ : ℝ} (h : pt x₁ y₁ = pt x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  exact ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩

private noncomputable def swapDrawing {m n : ℕ} (D : Drawing m n) : Drawing n m where
  pos := fun v => match v with
    | Sum.inl j => D.pos (Sum.inr j)
    | Sum.inr i => D.pos (Sum.inl i)
  pos_inj := by
    intro u v huv
    cases u <;> cases v <;> simp only at huv
    · have := D.pos_inj huv; exact congrArg Sum.inl (Sum.inr.inj this)
    · have := D.pos_inj huv; cases this
    · have := D.pos_inj huv; cases this
    · have := D.pos_inj huv; exact congrArg Sum.inr (Sum.inl.inj this)
  arc := fun e t => D.arc (e.2, e.1) (σ t)
  arc_cont := fun e => (D.arc_cont (e.2, e.1)).comp unitInterval.continuous_symm
  arc_inj := fun e => (D.arc_inj (e.2, e.1)).comp (fun a b h => by simpa using congrArg unitInterval.symm h)
  arc_zero := fun e => by simp [D.arc_one]
  arc_one := fun e => by simp [D.arc_zero]
  no_vertex := by
    intro e v hv1 hv2 hmem
    rcases hmem with ⟨t, ht⟩
    cases v with
    | inl j =>
      have hne : (Sum.inr j : Fin m ⊕ Fin n) ≠ Sum.inr e.1 := fun h => hv1 (congrArg Sum.inl (Sum.inr.inj h))
      exact D.no_vertex (e.2, e.1) (Sum.inr j) (by simp) hne ⟨σ t, ht⟩
    | inr i =>
      have hne : (Sum.inl i : Fin m ⊕ Fin n) ≠ Sum.inl e.2 := fun h => hv2 (congrArg Sum.inr (Sum.inl.inj h))
      exact D.no_vertex (e.2, e.1) (Sum.inl i) hne (by simp) ⟨σ t, ht⟩
  adjacent_meet := by
    intro e e' hne h1
    have hrange : ∀ f : Fin n × Fin m,
        Set.range (fun t : unitInterval => D.arc (f.2, f.1) (σ t)) = Set.range (D.arc (f.2, f.1)) := by
      intro f
      ext p; constructor
      · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨σ t, by simp⟩
    rw [hrange e, hrange e']
    have hne' : (e.2, e.1) ≠ (e'.2, e'.1) := fun h =>
      hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    exact D.adjacent_meet' (e.2, e.1) (e'.2, e'.1) hne' h1
  adjacent_meet' := by
    intro e e' hne h2
    have hrange : ∀ f : Fin n × Fin m,
        Set.range (fun t : unitInterval => D.arc (f.2, f.1) (σ t)) = Set.range (D.arc (f.2, f.1)) := by
      intro f
      ext p; constructor
      · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨σ t, by simp⟩
    rw [hrange e, hrange e']
    have hne' : (e.2, e.1) ≠ (e'.2, e'.1) := fun h =>
      hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    exact D.adjacent_meet (e.2, e.1) (e'.2, e'.1) hne' h2
  nonadjacent_meet := by
    intro e e' hna
    have hrange : ∀ f : Fin n × Fin m,
        Set.range (fun t : unitInterval => D.arc (f.2, f.1) (σ t)) = Set.range (D.arc (f.2, f.1)) := by
      intro f
      ext p; constructor
      · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨σ t, by simp⟩
    rw [hrange e, hrange e']
    have hna' : ¬ Adjacent (e.2, e.1) (e'.2, e'.1) := by
      intro h; apply hna; rcases h with h | h; exact Or.inr h; exact Or.inl h
    exact D.nonadjacent_meet (e.2, e.1) (e'.2, e'.1) hna'
  no_triple := by
    intro p hp e₁ e₂ e₃ h1 h2 h3
    have hp' : p ∉ Set.range D.pos := by
      rintro ⟨v, rfl⟩
      cases v with
      | inl i => exact hp ⟨Sum.inr i, rfl⟩
      | inr j => exact hp ⟨Sum.inl j, rfl⟩
    have hmem : ∀ f : Fin n × Fin m,
        p ∈ Set.range (fun t : unitInterval => D.arc (f.2, f.1) (σ t)) →
          p ∈ Set.range (D.arc (f.2, f.1)) := by
      rintro f ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
    have h := D.no_triple p hp' (e₁.2, e₁.1) (e₂.2, e₂.1) (e₃.2, e₃.1)
      (hmem e₁ h1) (hmem e₂ h2) (hmem e₃ h3)
    rcases h with h | h | h
    · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
    · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))

private lemma swapDrawing_crossings {m n : ℕ} (D : Drawing m n) :
    (swapDrawing D).crossings = D.crossings := by
  classical
  unfold Drawing.crossings
  congr 1
  refine Finset.card_bij (fun p _ => ((p.1.2, p.1.1), (p.2.2, p.2.1))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hna, ⟨x, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩⟩
    refine ⟨?_, ⟨x, ⟨σ t1, ht1⟩, ⟨σ t2, ht2⟩⟩⟩
    intro h; apply hna; rcases h with h | h; exact Or.inr h; exact Or.inl h
  · intro a _ b _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext
      (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1))
      (Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hna, ⟨x, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩⟩
    refine ⟨((q.1.2, q.1.1), (q.2.2, q.2.1)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ⟨x, ⟨σ t1, by simpa [swapDrawing] using ht1⟩, ⟨σ t2, by simpa [swapDrawing] using ht2⟩⟩⟩
    intro h; apply hna; rcases h with h | h; exact Or.inr h; exact Or.inl h

private lemma crK_comm (m n : ℕ) : crK m n = crK n m := by
  unfold crK
  have hset : Set.range (Drawing.crossings (m := m) (n := n)) =
      Set.range (Drawing.crossings (m := n) (n := m)) := by
    ext k; constructor
    · rintro ⟨D, rfl⟩; exact ⟨swapDrawing D, swapDrawing_crossings D⟩
    · rintro ⟨D, rfl⟩; exact ⟨swapDrawing D, swapDrawing_crossings D⟩
  rw [hset]

private noncomputable def starDrawing (m n : ℕ) (hm : m ≤ 1) : Drawing m n where
  pos := fun v => match v with
    | Sum.inl _ => pt 0 1
    | Sum.inr j => pt (j.val : ℝ) 0
  pos_inj := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl i' => exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j =>
        have h := (pt_injective huv).2
        norm_num at h
    | inr j =>
      cases v with
      | inl i =>
        have h := (pt_injective huv).2
        norm_num at h
      | inr j' =>
        have h := (pt_injective huv).1
        exact congrArg Sum.inr (Fin.ext (by exact_mod_cast h))
  arc := fun e t => pt ((t : ℝ) * (e.2.val : ℝ)) (1 - (t : ℝ))
  arc_cont := by
    intro e
    have hEq : (fun t : unitInterval => pt ((t : ℝ) * (e.2.val : ℝ)) (1 - (t : ℝ))) =
        (fun t : unitInterval => (1 - (t : ℝ)) • pt 0 1 + (t : ℝ) • pt (e.2.val : ℝ) 0) := by
      funext t
      ext i
      fin_cases i <;> simp [pt]
    rw [hEq]
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  arc_inj := by
    intro e t₁ t₂ h
    have h2 := (pt_injective h).2
    exact Subtype.ext (by linarith)
  arc_zero := by
    intro e; ext i; fin_cases i <;> simp [pt]
  arc_one := by
    intro e; ext i; fin_cases i <;> simp [pt]
  no_vertex := by
    intro e v hv1 hv2 hmem
    rcases hmem with ⟨t, ht⟩
    cases v with
    | inl i =>
      have : i = e.1 := Fin.ext (by omega)
      exact hv1 (congrArg Sum.inl this)
    | inr j =>
      have h01 := pt_injective ht
      have ht1 : (t : ℝ) = 1 := by linarith [h01.2]
      rw [ht1, one_mul] at h01
      have hj : j = e.2 := Fin.ext (by exact_mod_cast h01.1.symm)
      exact hv2 (congrArg Sum.inr hj)
  adjacent_meet := by
    intro e e' hne _
    ext p; constructor
    · rintro ⟨⟨t1, rfl⟩, ⟨t2, ht2⟩⟩
      have h01 := pt_injective ht2
      have ht : (t1 : ℝ) = (t2 : ℝ) := by linarith [h01.2]
      have hne2 : (e.2.val : ℝ) ≠ (e'.2.val : ℝ) := by
        intro heq
        have hj : e.2 = e'.2 := Fin.ext (by exact_mod_cast heq)
        have hi : e.1 = e'.1 := Fin.ext (by omega)
        exact hne (Prod.ext hi hj)
      have ht0 : (t1 : ℝ) = 0 := by
        rw [← ht] at h01
        have hmul : (t1 : ℝ) * ((e'.2.val : ℝ) - (e.2.val : ℝ)) = 0 := by linarith [h01.1]
        rcases mul_eq_zero.mp hmul with h | h
        · exact h
        · exact False.elim (hne2 (by linarith))
      simp only [Set.mem_singleton_iff]
      ext i; fin_cases i <;> simp [pt, ht0]
    · rintro rfl
      exact ⟨⟨0, by ext i; fin_cases i <;> simp [pt]⟩, ⟨0, by ext i; fin_cases i <;> simp [pt]⟩⟩
  adjacent_meet' := by
    intro e e' hne h2
    exfalso
    exact hne (Prod.ext (Fin.ext (by omega)) h2)
  nonadjacent_meet := by
    intro e e' hna
    exfalso
    exact hna (Or.inl (Fin.ext (by omega)))
  no_triple := by
    intro p hp e₁ e₂ e₃ h1 h2 h3
    rcases h1 with ⟨t1, rfl⟩
    rcases h2 with ⟨t2, ht2⟩
    have h01 := pt_injective ht2
    have ht : (t1 : ℝ) = (t2 : ℝ) := by linarith [h01.2]
    by_cases ht0 : (t1 : ℝ) = 0
    · exfalso
      apply hp
      refine ⟨Sum.inl e₁.1, ?_⟩
      ext i; fin_cases i <;> simp [pt, ht0]
    · rw [← ht] at h01
      have heq2 : (e₂.2.val : ℝ) = (e₁.2.val : ℝ) := mul_left_cancel₀ ht0 h01.1
      have hj : e₁.2 = e₂.2 := Fin.ext (by exact_mod_cast heq2.symm)
      have hi : e₁.1 = e₂.1 := Fin.ext (by omega)
      exact Or.inl (Prod.ext hi hj)

private lemma crK_eq_zero_of_le_one {m n : ℕ} (hm : m ≤ 1) : crK m n = 0 := by
  classical
  have hzero : (starDrawing m n hm).crossings = 0 := by
    unfold Drawing.crossings
    have hempty : (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) =>
        ¬ Adjacent p.1 p.2 ∧
          (Set.range ((starDrawing m n hm).arc p.1) ∩
            Set.range ((starDrawing m n hm).arc p.2)).Nonempty) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hna, _⟩
      exact hna (Or.inl (Fin.ext (by omega)))
    rw [hempty]
    simp
  have hmem : 0 ∈ Set.range (Drawing.crossings (m := m) (n := n)) :=
    ⟨starDrawing m n hm, hzero⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

/-- Zarankiewicz upper bound for `2 ≤ m ≤ n`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    crK m n ≤ (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)

/-- Lower bound for `2 ≤ m ≤ 6` and `m ≤ n`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m ≤ 6 → m ≤ n →
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤ crK m n

/-- Lower bound for `7 ≤ m ≤ n`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 7 ≤ m → m ≤ n →
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤ crK m n

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_the_crossing_number_of_the_complete_bipartite_graph.main := by
  intro h1 h2 h3 m n
  have hsolve : ∀ a b : ℕ, a ≤ b →
      crK a b = (a / 2) * ((a - 1) / 2) * (b / 2) * ((b - 1) / 2) := by
    intro a b hab
    by_cases ha1 : a ≤ 1
    · rw [crK_eq_zero_of_le_one ha1]
      have : (a - 1) / 2 = 0 := by omega
      simp [this]
    · have ha2 : 2 ≤ a := by omega
      apply le_antisymm (h1 a b ha2 hab)
      by_cases ha6 : a ≤ 6
      · exact h2 a b ha2 ha6 hab
      · exact h3 a b (by omega) hab
  by_cases hmn : m ≤ n
  · exact hsolve m n hmn
  · rw [crK_comm m n, hsolve n m (by omega)]
    ring

end OMA.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R2
