import OMAReductions.R_wp_rokhlin_s_R1

/-!
# Time-Shift Normalization, Null-Set Discharge, and `k = 3` vs `k ≥ 4` Split for Rokhlin's Multiple Mixing (`R1.H2`)

Unconditionally establishes two reductions for Rokhlin's `k`-fold mixing step (`k ≥ 3`):
1. **Null-set discharge**: if `μ (A i) = 0` for any `i : Fin k`, both sides vanish identically
   and the limit holds trivially.
2. **Time-shift normalization**: by measure preservation of `T^[d r 0]`, shifting
   `d' r i = d r i - d r 0` preserves every intersection measure (both on `Fin k` and on every
   proper subset `J ⊂ Fin k`), reducing to sequences with `∀ r, d r 0 = 0`.

We then split the remaining non-null, shift-normalized problem into `k = 3` (3-fold mixing from
2-fold mixing, `H1`) and `4 ≤ k` (higher-order `k`-fold mixing, `H2`).
-/

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OMA.R_wp_rokhlin_s_R1_H2_R2

private lemma measure_inter_shift {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {ι : Type*} [Countable ι]
    (m : ℕ) (e : ι → ℕ) (hm : ∀ i, m ≤ e i)
    (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i)) :
    μ (⋂ i, (T^[e i]) ⁻¹' S i) = μ (⋂ i, (T^[e i - m]) ⁻¹' S i) := by
  have heq : (⋂ i, (T^[e i]) ⁻¹' S i) = (T^[m]) ⁻¹' (⋂ i, (T^[e i - m]) ⁻¹' S i) := by
    rw [Set.preimage_iInter]
    apply Set.iInter_congr
    intro i
    have hadd : e i - m + m = e i := Nat.sub_add_cancel (hm i)
    conv_lhs => rw [← hadd, Function.iterate_add, Set.preimage_comp]
  rw [heq]
  have hmeas : MeasurableSet (⋂ i, (T^[e i - m]) ⁻¹' S i) :=
    MeasurableSet.iInter fun i => (hS i).preimage (T.measurable.iterate _)
  exact (hT.iterate m).measure_preimage hmeas.nullMeasurableSet

private lemma tendsto_of_null_factor {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {k : ℕ} (d : ℕ → Fin k → ℕ)
    (A : Fin k → Set X) (hA : ∀ i, MeasurableSet (A i))
    {i₀ : Fin k} (hzero : μ (A i₀) = 0) :
    Tendsto (fun r => μ (⋂ i, (T^[d r i]) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  have hprod : (∏ i : Fin k, μ (A i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
  have hseq : (fun r => μ (⋂ i, (T^[d r i]) ⁻¹' A i)) = fun _ => (0 : ENNReal) := by
    ext r
    have hle : μ (⋂ i, (T^[d r i]) ⁻¹' A i) ≤ μ ((T^[d r i₀]) ⁻¹' A i₀) :=
      measure_mono (Set.iInter_subset _ i₀)
    have hpres : μ ((T^[d r i₀]) ⁻¹' A i₀) = μ (A i₀) :=
      (hT.iterate (d r i₀)).measure_preimage (hA i₀).nullMeasurableSet
    rw [hpres, hzero] at hle
    exact le_zero_iff.mp hle
  rw [hprod, hseq]
  exact tendsto_const_nhds

/-- Shift-normalized 3-fold mixing (`k = 3`, `d r 0 = 0`, non-null measurable sets) from 2-fold mixing. -/
def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X),
    MeasurePreserving T μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    ∀ d : ℕ → Fin 3 → ℕ,
      (∀ r, d r 0 = 0) →
      (∀ r i j, i < j → d r i + r < d r j) →
      (∀ J : Finset (Fin 3), J ≠ Finset.univ → ∀ s : J → Set X,
        (∀ j, MeasurableSet (s j)) →
        Tendsto (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop (𝓝 (∏ j : J, μ (s j)))) →
      ∀ A : Fin 3 → Set X, (∀ i, MeasurableSet (A i)) → (∀ i, μ (A i) ≠ 0) →
        Tendsto (fun r => μ (⋂ i, (T^[d r i]) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i)))

/-- Shift-normalized higher-order mixing (`4 ≤ k`, `d r 0 = 0`, non-null measurable sets) from
proper sub-rectangle mixing. -/
def H2 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X),
    MeasurePreserving T μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    ∀ (k : ℕ) (hk : 4 ≤ k),
    ∀ d : ℕ → Fin k → ℕ,
      (∀ r, d r ⟨0, by omega⟩ = 0) →
      (∀ r i j, i < j → d r i + r < d r j) →
      (∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set X,
        (∀ j, MeasurableSet (s j)) →
        Tendsto (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop (𝓝 (∏ j : J, μ (s j)))) →
      ∀ A : Fin k → Set X, (∀ i, MeasurableSet (A i)) → (∀ i, μ (A i) ≠ 0) →
        Tendsto (fun r => μ (⋂ i, (T^[d r i]) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i)))

theorem main : H1 → H2 → OMA.R_wp_rokhlin_s_R1.H2 := by
  intro h1 h2 X _ μ _ T hT hmix k hk3 d hd hprop A hA
  by_cases hnull : ∃ i : Fin k, μ (A i) = 0
  · obtain ⟨i₀, hi₀⟩ := hnull
    exact tendsto_of_null_factor hT d A hA hi₀
  · push Not at hnull
    let i₀ : Fin k := ⟨0, by omega⟩
    let d' : ℕ → Fin k → ℕ := fun r i => d r i - d r i₀
    have hle0 : ∀ r (i : Fin k), d r i₀ ≤ d r i := by
      intro r i
      by_cases hi : i = i₀
      · subst hi; exact le_rfl
      · have hlt : i₀ < i := by
          rw [Fin.lt_def]
          have hv : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
          dsimp only [i₀]
          omega
        have := hd r i₀ i hlt
        omega
    have hd'0 : ∀ r, d' r i₀ = 0 := fun r => Nat.sub_self (d r i₀)
    have hd' : ∀ r i j, i < j → d' r i + r < d' r j := by
      intro r i j hij
      have h1' := hd r i j hij
      have hi0 := hle0 r i
      have hj0 := hle0 r j
      dsimp only [d']
      omega
    have hprop' : ∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set X,
        (∀ j, MeasurableSet (s j)) →
        Tendsto (fun r => μ (⋂ j : J, (T^[d' r j]) ⁻¹' s j)) atTop (𝓝 (∏ j : J, μ (s j))) := by
      intro J hJ s hs
      have hfun : (fun r => μ (⋂ j : J, (T^[d' r j]) ⁻¹' s j)) =
          (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) := by
        ext r
        exact (measure_inter_shift hT (d r i₀) (fun j : J => d r j.val)
          (fun j => hle0 r j.val) s hs).symm
      rw [hfun]
      exact hprop J hJ s hs
    have hgoal_eq : (fun r => μ (⋂ i, (T^[d r i]) ⁻¹' A i)) =
        (fun r => μ (⋂ i, (T^[d' r i]) ⁻¹' A i)) := by
      ext r
      exact measure_inter_shift hT (d r i₀) (fun i => d r i) (fun i => hle0 r i) A hA
    rw [hgoal_eq]
    by_cases hk_eq : k = 3
    · subst hk_eq
      exact h1 X μ T hT hmix d' hd'0 hd' hprop' A hA hnull
    · exact h2 X μ T hT hmix k (by omega) d' hd'0 hd' hprop' A hA hnull

end OMA.R_wp_rokhlin_s_R1_H2_R2
