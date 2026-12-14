import OMAReductions.R_arxiv_2608_06625_R1
import Mathlib

/-!
# Separating the first harmonic of a cable

Use the midpoint convention at jumps of the torus signature. The two
inputs separate the topological signature formula from a finite lattice
calculation. The companion disappears by translation through one sheet.
-/

namespace OMA.R_arxiv_2608_06625_R1_H3_R1

open OMA.S_arxiv_2608_06625 MeasureTheory
open scoped Real

private lemma shift (t d : ℝ) : Complex.exp (((t + d : ℝ) : ℂ) * Complex.I) = Complex.exp ((d : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
  simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
  exact mul_comm _ _

private lemma cancel (p : ℕ) (hp : 1 < p) (f : ℝ → ℂ)
    (hf : Function.Periodic f (2 * π / p)) :
    (∫ t in (0 : ℝ)..2 * π, Complex.exp ((t : ℂ) * Complex.I) * f t) = 0 := by
  let d := 2 * π / p
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ π := (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr
    (by nlinarith [Real.pi_pos])
  have ne : Complex.exp ((d : ℂ) * Complex.I) ≠ 1 := by
    have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      (show d ∈ Set.Icc (0 : ℝ) π from ⟨hd.le, hd'⟩) hd
    intro e
    have := congrArg Complex.re e
    simp only [Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
    simp [this] at h
  let g := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * f t
  have hper : Function.Periodic f (2 * π) := by
    have h := hf.nat_mul p
    rwa [mul_div_cancel₀ _ (by linarith : (p : ℝ) ≠ 0)] at h
  have hg : Function.Periodic g (2 * π) := by
    intro t
    dsimp [g]
    rw [shift, hper t]
    simp [Complex.exp_two_pi_mul_I]
  have e : Complex.exp ((d : ℂ) * Complex.I) * (∫ t in (0 : ℝ)..2 * π, g t) = ∫ t in (0 : ℝ)..2 * π, g t := by
    have hfun : (fun t : ℝ => Complex.exp ((d : ℂ) * Complex.I) * g t) = fun t => g (t + d) := by
      funext t
      dsimp [g, d]
      rw [shift, hf t, mul_assoc]
    rw [← intervalIntegral.integral_const_mul, hfun, intervalIntegral.integral_comp_add_right]
    simpa [add_comm] using hg.intervalIntegral_add_eq d 0
  exact (mul_eq_zero.mp (show (Complex.exp ((d : ℂ) * Complex.I) - 1) * (∫ t in (0 : ℝ)..2 * π, g t) = 0 by
    rw [sub_mul, one_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr ne)

/-- A concordance invariant signature with a periodic remainder on cables.
The sign of the torus contribution is immaterial. -/
def H1 : Prop :=
  let pattern (p a : ℕ) (x : ℝ) : ℂ :=
    ∑ i ∈ Finset.Ico 1 p, ∑ j ∈ Finset.Ico 1 a,
      let d := (i : ℝ) / p + (j : ℝ) / a - Int.fract (x / (2 * π))
      if d = 0 ∨ d = 1 then 0 else if 0 < d ∧ d < 1 then -1 else 1
  ∃ S : (ℝ → E) → ℝ → ℂ, (∀ J C, RibbonConcordant J C → S J = S C) ∧
    ∀ (p : ℕ) (q : ℤ) (K C : ℝ → E), 1 < p → IsCable p q K C →
      ∃ (u : ℂ) (f : ℝ → ℂ), ‖u‖ = 1 ∧ Function.Periodic f (2 * π / p) ∧
        IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * f t) volume 0 (2 * π) ∧
        ∀ t, S C t = u * pattern p q.natAbs t + f t

/-- The finite lattice sum, without any knot data. -/
def H2 : Prop :=
  let pattern (p a : ℕ) (x : ℝ) : ℂ :=
    ∑ i ∈ Finset.Ico 1 p, ∑ j ∈ Finset.Ico 1 a,
      let d := (i : ℝ) / p + (j : ℝ) / a - Int.fract (x / (2 * π))
      if d = 0 ∨ d = 1 then 0 else if 0 < d ∧ d < 1 then -1 else 1
  ∀ p a : ℕ, 1 < p → p.Coprime a →
    IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * pattern p a t) volume 0 (2 * π) ∧
    ‖∫ t in (0 : ℝ)..2 * π, Complex.exp ((t : ℂ) * Complex.I) * pattern p a t‖ / 2 =
      if a = 1 then 0 else (Real.tan (π / ((p : ℝ) * a)))⁻¹

theorem main : H1 → H2 → OMA.R_arxiv_2608_06625_R1.H3 := by
  let pattern (p a : ℕ) (x : ℝ) : ℂ :=
    ∑ i ∈ Finset.Ico 1 p, ∑ j ∈ Finset.Ico 1 a,
      let d := (i : ℝ) / p + (j : ℝ) / a - Int.fract (x / (2 * π))
      if d = 0 ∨ d = 1 then 0 else if 0 < d ∧ d < 1 then -1 else 1
  rintro ⟨S, hinv, cable⟩ lattice
  refine ⟨fun C => ‖∫ t in (0 : ℝ)..2 * π, Complex.exp ((t : ℂ) * Complex.I) * S C t‖ / 2, ?_, ?_⟩
  · intro J C h
    dsimp only
    rw [hinv J C h]
  intro p q K C hp hc
  obtain ⟨u, f, hu, hf, hfi, hs⟩ := cable p q K C hp hc
  obtain ⟨hi, he⟩ := lattice p q.natAbs hp hc.2.1
  have split : (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * S C t) =
      fun t : ℝ => u * (Complex.exp ((t : ℂ) * Complex.I) * pattern p q.natAbs t) + Complex.exp ((t : ℂ) * Complex.I) * f t := by
    funext t
    rw [hs]
    ring
  dsimp only
  change IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * pattern p q.natAbs t) volume 0 (2 * π) at hi
  rw [split, intervalIntegral.integral_add (hi.const_mul u) hfi,
    intervalIntegral.integral_const_mul, cancel p hp f hf, add_zero, norm_mul, hu, one_mul, he]

end OMA.R_arxiv_2608_06625_R1_H3_R1
