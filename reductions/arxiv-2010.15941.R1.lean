import OMAStatements.S_arxiv_2010_15941
import Mathlib

/-!
# Escape of finite-place proximity

Average the positive logarithmic proximity over the distinct conjugates
of a parameter. A uniform lower bound for finite sums and decay at each
fixed place force the support to escape every prescribed finite set.
-/

namespace OMA.R_arxiv_2010_15941_R1

open NumberField IsDedekindDomain Filter
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

private abbrev Place (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (RingOfIntegers K)

private def criticalRepeat (d : ℕ) (c : AlgebraicClosure K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ((fun z => z ^ d + c)^[m]) 0 = ((fun z => z ^ d + c)^[n]) 0

private def centered (v : Place K) (w : Valuation (AlgebraicClosure K) ℝ≥0) : Prop :=
  (∀ x : RingOfIntegers K, w (algebraMap K (AlgebraicClosure K) (x : K)) ≤ 1) ∧
  (∀ x : RingOfIntegers K,
    w (algebraMap K (AlgebraicClosure K) (x : K)) < 1 ↔ x ∈ v.asIdeal) ∧
  ∃ p : ℕ, p.Prime ∧ w p = (p : ℝ≥0)⁻¹

private def orbit (c : AlgebraicClosure K) : Set (AlgebraicClosure K) :=
  {x | ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ c = x}

private noncomputable def proximity (w : Valuation (AlgebraicClosure K) ℝ≥0)
    (a c : AlgebraicClosure K) : ℝ :=
  if w a ≤ 1 then
    (∑ᶠ x : orbit c, max 0 (-Real.log (w (x.val - a) : ℝ))) / (orbit c).ncard
  else 0

omit [NumberField K] in
private lemma vanishes {w : Valuation (AlgebraicClosure K) ℝ≥0}
    {a c : AlgebraicClosure K}
    (h : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      w a ≤ 1 → 1 ≤ w (σ c - a)) : proximity w a c = 0 := by
  unfold proximity
  split
  · rename_i ha
    have zero (x : orbit c) : max 0 (-Real.log (w (x.val - a) : ℝ)) = 0 := by
      obtain ⟨σ,hσ⟩ := x.property
      rw [← hσ]
      exact max_eq_left (neg_nonpos.mpr (Real.log_nonneg (by exact_mod_cast h σ ha)))
    simp [zero]
  · rfl

/-- Positive aggregate proximity for all but finitely many critical parameters. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 2 ≤ d →
  ∀ a : AlgebraicClosure K, ¬ criticalRepeat d a →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in cofinite, criticalRepeat d c →
      ∃ (T : Finset (Place K)) (w : Place K → Valuation (AlgebraicClosure K) ℝ≥0),
        (∀ v ∈ T, centered v (w v)) ∧ δ ≤ ∑ v ∈ T, proximity (w v) a c

/-- At a fixed finite place the conjugate average tends uniformly to zero. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 2 ≤ d →
  ∀ a : AlgebraicClosure K, ¬ criticalRepeat d a → ∀ (v : Place K) (ε : ℝ), 0 < ε →
    ∀ᶠ c in cofinite, criticalRepeat d c → ∀ w, centered v w → proximity w a c ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_15941.main := by
  classical
  intro mass decay K _ _ S d hd a ha
  obtain ⟨δ,hδ,hm⟩ := mass K d hd a ha
  let ε := δ / ((S.card : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  have small : (S.card : ℝ) * ε < δ := by
    have eq : ((S.card : ℝ) + 1) * ε = δ := mul_div_cancel₀ _ (by positivity)
    linarith
  have localBound := (eventually_all_finset S).mpr (fun v _ => decay K d hd a ha v ε he)
  have aux (s : Set (AlgebraicClosure K)) (h : ∀ᶠ x in cofinite, x ∉ s) : s.Finite := by
    simpa using Filter.eventually_cofinite.mp h
  apply aux
  filter_upwards [hm,localBound] with c hc hb
  rintro ⟨hp,hi⟩
  obtain ⟨T,w,hw,ht⟩ := hc hp
  have eq : ∑ v ∈ T ∩ S, proximity (w v) a c = ∑ v ∈ T, proximity (w v) a c := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro v hv hn
    have hvs : v ∉ S := fun h => hn (Finset.mem_inter.mpr ⟨hv,h⟩)
    obtain ⟨h1,h2,_⟩ := hw v hv
    exact vanishes fun σ => (hi v hvs (w v) h1 h2 σ (AlgEquiv.refl)).1
  rw [← eq] at ht
  apply small.not_ge
  calc
    δ ≤ _ := ht
    _ ≤ ∑ _v ∈ T ∩ S, ε := Finset.sum_le_sum fun v hv =>
      hb v (Finset.mem_inter.mp hv).2 hp (w v) (hw v (Finset.mem_inter.mp hv).1)
    _ = ((T ∩ S).card : ℝ) * ε := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) he.le

end OMA.R_arxiv_2010_15941_R1
