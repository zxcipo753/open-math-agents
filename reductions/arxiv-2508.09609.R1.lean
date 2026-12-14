import OMAStatements.S_arxiv_2508_09609

/-!
# Continuation via the first energy crossing

A finite lifespan would force the continuous squared norm to cross a
fixed threshold. At its first crossing the a priori estimate can be
applied with that very threshold as the bound on the preceding interval.
Only finite-time estimates are needed.
-/

namespace OMA.R_arxiv_2508_09609_R1

open OMA.S_arxiv_2508_09609 Set
open scoped ContDiff

/-- Local existence with the finite-time blowup alternative in the squared norm. -/
def H1 : Prop :=
  ∀ a : Space → Space, ContDiff ℝ ∞ a → (∀ n, SpatiallySquareIntegrable n a) →
    (∀ x, divergence a x = 0) →
    (∃ u p, IsGlobalSolution a u p) ∨
    ∃ (T : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
      0 < T ∧ u 0 = a ∧ (∀ x, ContinuousAt (fun t => u t x) 0) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2)
        (Ioo 0 T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ∀ n, SpatiallySquareIntegrable n (u t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : Space, divergence (u t) x = 0 ∧
        deriv (fun s => u s x) t +
          (∑ i : Fin 3, (u t x i) • coordDeriv i (u t) x) -
          coordDeriv 0 (coordDeriv 0 (u t)) x + pressureGrad (p t) x = 0) ∧
      ContinuousOn (fun t => h3Energy (u t)) (Ico 0 T) ∧
      (∀ M : ℝ, ∃ t ∈ Ico 0 T, M < h3Energy (u t))

/-- A quadratic error in the squared norm, uniform in the time horizon. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
    0 < T → (∀ x, ContinuousAt (fun t => u t x) 0) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Ioo 0 T ×ˢ univ) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Ioo 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ n, SpatiallySquareIntegrable n (u t)) →
    (∀ t ∈ Ioo 0 T, ∀ x : Space, divergence (u t) x = 0 ∧
      deriv (fun s => u s x) t +
        (∑ i : Fin 3, (u t x i) • coordDeriv i (u t) x) -
        coordDeriv 0 (coordDeriv 0 (u t)) x + pressureGrad (p t) x = 0) →
    ContinuousOn (fun t => h3Energy (u t)) (Ico 0 T) →
    ∀ t ∈ Ioo 0 T, ∀ M : ℝ, (∀ s ∈ Icc 0 t, h3Energy (u s) ≤ M) →
      h3Energy (u t) ≤ 2 * h3Energy (u 0) + C * M ^ 2

lemma firstHit {E : ℝ → ℝ} {T r : ℝ} (hc : ContinuousOn E (Ico 0 T))
    (h0 : E 0 < r) (hb : ∃ b ∈ Ico 0 T, r < E b) :
    ∃ t ∈ Ioo 0 T, E t = r ∧ ∀ s ∈ Icc 0 t, E s ≤ r := by
  obtain ⟨b, ⟨hb, hT⟩, high⟩ := hb
  have cont : ContinuousOn E (Icc 0 b) :=
    hc.mono fun _ h => ⟨h.1, h.2.trans_lt hT⟩
  have compact : IsCompact (Icc 0 b ∩ E ⁻¹' {r}) :=
    isCompact_Icc.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hb cont (show r ∈ Icc (E 0) (E b) from
    ⟨h0.le, high.le⟩)
  obtain ⟨t, ⟨ht, et⟩, least⟩ := compact.exists_isLeast ⟨x, hx, ex⟩
  change E t = r at et
  have pos : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact h0.ne et)
  refine ⟨t, ⟨pos, ht.2.trans_lt hT⟩, et, fun s hs => ?_⟩
  by_contra! hs'
  obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hs.1
    (cont.mono (Icc_subset_Icc_right (hs.2.trans ht.2)))
    (show r ∈ Icc (E 0) (E s) from ⟨h0.le, hs'.le⟩)
  have ty := least (show y ∈ Icc 0 b ∩ E ⁻¹' {r} from
    ⟨⟨hy.1, hy.2.trans (hs.2.trans ht.2)⟩, ey⟩)
  exact hs'.ne (et.symm.trans (congrArg E (le_antisymm (ty.trans hy.2) hs.2)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2508_09609.main := by
  rintro continuation ⟨C, hC, estimate⟩
  let r := 1 / (2 * C)
  have hr : 0 < r := by unfold r; positivity
  have balance : C * r ^ 2 = r / 2 := by unfold r; field_simp
  refine ⟨Real.sqrt (r / 4), by positivity, ?_⟩
  intro a smooth integrable div small
  rw [Real.sq_sqrt (by positivity)] at small
  rcases continuation a smooth integrable div with done |
    ⟨T, u, p, hT, init, trace, hu, hp, hi, eqn, hc, blow⟩
  · exact done
  rw [← init] at small
  obtain ⟨t, ht, et, bound⟩ := firstHit hc (r := r) (by linarith) (blow r)
  have h := estimate T u p hT trace hu hp hi eqn hc t ht r bound
  rw [et, balance] at h
  linarith

end OMA.R_arxiv_2508_09609_R1
