import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1_H2_R1

/-!
# Orienting monochromatic progressions on finite intervals

For each monochromatic triple choose its midpoint as a source or a sink.
Only the two edges incident with the midpoint are needed. The local problem
is to avoid cycles and keep the starting labels of paths ending at each
fixed vertex bounded independently of the interval.

For the transfer, encode the inclusive predecessor set of a vertex in binary.
Each edge strictly enlarges this set. Incomparable vertices also get distinct
codes, so no tie breaking or choice of a common ordering of the intervals
is needed.
-/

namespace OMA.R_Erdos197_erdos_197_R1_H2_R1_H2_R1_H1_R1

open Finset Relation

/-- A single envelope for the starting labels of all nonempty paths.
The switch at (start, step) makes the midpoint a source or a sink.
Only colors and switches inside the interval matter. -/
def H1 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, ∃ c : ℕ → Bool, ∃ s : ℕ → ℕ → Bool,
    let edge := fun u v : ℕ =>
      ∃ x d : ℕ, 1 ≤ d ∧ x + 2*d < n ∧ c x = c (x+d) ∧ c (x+d) = c (x+2*d) ∧
        ((s x d = true ∧ u = x+d ∧ (v = x ∨ v = x+2*d)) ∨
         (s x d = false ∧ v = x+d ∧ (u = x ∨ u = x+2*d)))
    c 0 = false ∧ ∀ u v, TransGen edge u v → u ≠ v ∧ u ≤ B v

/-- Uniform bounded rankings for directed graphs with bounded predecessor labels. -/
def H2 : Prop :=
  ∀ B : ℕ → ℕ, ∃ b : ℕ → ℕ, ∀ R : ℕ → ℕ → Prop,
    (∀ u v, TransGen R u v → u ≠ v ∧ u ≤ B v) →
    ∃ r : (x : ℕ) → Fin (b x + 1), Function.Injective (fun x => (r x : ℕ)) ∧
      ∀ u v, R u v → (r u : ℕ) < r v

/-- Binary encoding of finite principal ideals proves the ranking step. -/
theorem binary_ranking : H2 := by
  classical
  intro B
  let I (x : ℕ) := range (max x (B x) + 1)
  refine ⟨fun x => ∑ i ∈ I x, 2 ^ i, ?_⟩
  intro R h
  let A (x : ℕ) := (I x).filter fun i => i = x ∨ TransGen R i x
  have mem (i x : ℕ) : i ∈ A x ↔ i = x ∨ TransGen R i x := by
    refine ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨?_, hi⟩⟩
    apply mem_range.mpr
    rcases hi with rfl | hp
    · omega
    · have := (h i x hp).2
      omega
  let r (x : ℕ) : Fin ((∑ i ∈ I x, 2 ^ i) + 1) :=
    ⟨∑ i ∈ A x, 2 ^ i, Nat.lt_succ_of_le (sum_le_sum_of_subset (filter_subset _ _))⟩
  have inj : Function.Injective (fun x => (r x : ℕ)) := by
    intro x y he
    have heq : A x = A y := geomSum_injective (by decide : 2 ≤ 2) he
    have hx := (mem x y).mp (heq ▸ ((mem x x).mpr (Or.inl rfl)) : x ∈ A y)
    have hy := (mem y x).mp (heq.symm ▸ ((mem y y).mpr (Or.inl rfl)) : y ∈ A x)
    rcases hx with hxy | hxy
    · exact hxy
    rcases hy with hyx | hyx
    · exact hyx.symm
    exact ((h x x (hxy.trans hyx)).1 rfl).elim
  refine ⟨r, inj, ?_⟩
  intro x y hxy
  have sub : A x ⊆ A y := by
    intro i hi
    apply (mem i y).mpr
    right
    rcases (mem i x).mp hi with rfl | hp
    · exact .single hxy
    · exact hp.tail hxy
  have le : (r x : ℕ) ≤ r y := sum_le_sum_of_subset sub
  exact lt_of_le_of_ne le (fun he => (h x y (.single hxy)).1 (inj he))

private theorem along_paths {R : ℕ → ℕ → Prop} (r : ℕ → ℕ)
    (step : ∀ a b, R a b → r a < r b) {u v : ℕ} (path : TransGen R u v) :
    r u < r v := by
  induction path with
  | single e => exact step _ _ e
  | tail _ e ih => exact ih.trans (step _ _ e)

/-- The envelope is necessary as well. For global ranks, the labels of
all vertices ranked below a fixed vertex form a finite set. -/
theorem of_global_ranks (h : OMA.R_Erdos197_erdos_197_R1_H2_R1.H2) : H1 := by
  classical
  obtain ⟨c, r, hc, hi, _, ha⟩ := h
  have bounded (v : ℕ) : ∃ m : ℕ, ∀ u, r u < r v → u ≤ m := by
    obtain ⟨m, hm⟩ := ((Set.finite_Iio (r v)).preimage hi.injOn).bddAbove
    exact ⟨m, fun _ hu => hm hu⟩
  choose B hB using bounded
  refine ⟨B, fun n => ⟨c, fun x d => decide (r (x+d) < r x), hc, ?_⟩⟩
  intro u v path
  have inc : r u < r v := by
    refine along_paths r ?_ path
    rintro a b ⟨x,d,hd,_,hx,hy,hor⟩
    have h₁ : r x ≠ r (x+d) := hi.ne (by omega)
    have h₂ : r (x+d) ≠ r (x+2*d) := hi.ne (by omega)
    have hfree := ha x d hd hx hy
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hor
    rcases hor with ⟨hs,rfl,rfl | rfl⟩ | ⟨hs,rfl,rfl | rfl⟩ <;> omega
  exact ⟨fun he => inc.ne (congrArg r he), hB v u inc⟩

theorem main : H1 → H2 → OMA.R_Erdos197_erdos_197_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨B, localGraphs⟩ ranking
  obtain ⟨b, hb⟩ := ranking B
  refine ⟨b, fun F => ?_⟩
  let n := F.sup id + 1
  obtain ⟨c, s, hc, hp⟩ := localGraphs n
  obtain ⟨r, hi, hr⟩ := hb _ hp
  refine ⟨c, r, hc, fun _ _ _ _ he => hi he, ?_⟩
  intro x d hd _ _ hz h₁ h₂
  have hlt : x + 2*d < n := Nat.lt_succ_of_le (le_sup (f := id) hz)
  cases hs : s x d with
  | false =>
    have left := hr x (x+d) ⟨x,d,hd,hlt,h₁,h₂,Or.inr ⟨hs,rfl,Or.inl rfl⟩⟩
    have right := hr (x+2*d) (x+d) ⟨x,d,hd,hlt,h₁,h₂,Or.inr ⟨hs,rfl,Or.inr rfl⟩⟩
    exact ⟨fun h => (not_lt_of_ge right.le) h.2, fun h => (not_lt_of_ge left.le) h.2⟩
  | true =>
    have left := hr (x+d) x ⟨x,d,hd,hlt,h₁,h₂,Or.inl ⟨hs,rfl,Or.inl rfl⟩⟩
    have right := hr (x+d) (x+2*d) ⟨x,d,hd,hlt,h₁,h₂,Or.inl ⟨hs,rfl,Or.inr rfl⟩⟩
    exact ⟨fun h => (not_lt_of_ge left.le) h.1, fun h => (not_lt_of_ge right.le) h.1⟩

end OMA.R_Erdos197_erdos_197_R1_H2_R1_H2_R1_H1_R1
