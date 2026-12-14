import OMAReductions.R_arxiv_2007_03664_R1

namespace OMA.R_arxiv_2007_03664_R1_H1_R1

open Filter OMA.S_arxiv_2007_03664
open scoped Classical Topology

/-- A coefficient congruence with partitions into parts congruent to ±1 modulo five. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, f0 n =
    (Nat.card {p : Nat.Partition n // ∀ d ∈ p.parts, d % 5 = 1 ∨ d % 5 = 4} : ℚ) + 2 * z

/-- Only a smoothed estimate is needed. The ramp has a real cutoff in the
central half of the summation window. -/
def H2 : Prop :=
  let P := fun n : ℕ => Even (Nat.card
    {p : Nat.Partition n // ∀ d ∈ p.parts, d % 5 = 1 ∨ d % 5 = 4})
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    let X := (N : ℝ) + 1
    ∀ x ∈ Set.Icc (X / 2) (3 * X / 2),
      |(∑ n ∈ (Finset.range (2 * (N + 1))).filter P, max (x - n) 0) -
        3 / 8 * x ^ 2| ≤ η * X ^ 2

lemma difference (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ℝ) (hh : 0 < h) :
    let X := (N : ℝ) + 1
    let S := (Finset.range (2 * (N + 1))).filter P
    let F := fun x : ℝ => ∑ n ∈ S, max (x - n) 0
    let C := (((Finset.range (N + 1)).filter P).card : ℝ)
    F X - F (X - h) ≤ h * C ∧ h * C ≤ F (X + h) - F X := by
  intro X S F C
  have count : h * C = ∑ n ∈ S, if n < N + 1 then h else 0 := by
    rw [← Finset.sum_filter]
    have eq : S.filter (fun n => n < N + 1) = (Finset.range (N + 1)).filter P := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨by omega, a.2⟩, a.1⟩⟩
    rw [eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [count]
  unfold F
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro n _ <;> split
  · grind
  · have hn : X ≤ (n : ℝ) := by unfold X; exact_mod_cast (by omega : N + 1 ≤ n)
    grind
  · have hn : (n : ℝ) ≤ X := by unfold X; exact_mod_cast (by omega : n ≤ N + 1)
    grind
  · grind

theorem main : H1 → H2 → OMA.R_arxiv_2007_03664_R1.H1 := by
  intro coeff smooth
  let a := fun n : ℕ => Nat.card
    {p : Nat.Partition n // ∀ d ∈ p.parts, d % 5 = 1 ∨ d % 5 = 4}
  let P := fun n => Even (a n)
  have parity : (fun n => ∃ m : ℤ, f0 n = 2 * m) = P := by
    funext n
    apply propext
    obtain ⟨z, hz⟩ := coeff n
    change f0 n = (a n : ℚ) + 2 * z at hz
    constructor
    · rintro ⟨m, hm⟩
      have he : (a n : ℚ) = 2 * ((m : ℚ) - z) := by linarith
      have hi : (a n : ℤ) = 2 * (m - z) := by exact_mod_cast he
      exact ⟨(m - z).toNat, by omega⟩
    · rintro ⟨u, hu⟩
      refine ⟨u + z, ?_⟩
      rw [hz, hu]
      push_cast
      ring
  change ParityType f0 (3 / 4)
  unfold ParityType
  simp only [parity]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := min ε (1 / 2)
  have ht : 0 < t := lt_min he (by norm_num)
  have half : t ≤ 1 / 2 := min_le_right _ _
  filter_upwards [smooth (t ^ 2 / 8) (by positivity)] with N est
  let X := (N : ℝ) + 1
  have hx : 0 < X := by unfold X; positivity
  let h := t * X
  have hh : 0 < h := mul_pos ht hx
  have small : h ≤ X / 2 := by unfold h; nlinarith
  obtain ⟨lo, hi⟩ := difference N P h hh
  have e₀ := abs_le.mp (est X ⟨by change X / 2 ≤ X; linarith, by change X ≤ 3 * X / 2; linarith⟩)
  have e₁ := abs_le.mp (est (X - h) (by change X - h ∈ Set.Icc (X / 2) (3 * X / 2); constructor <;> linarith))
  have e₂ := abs_le.mp (est (X + h) (by change X + h ∈ Set.Icc (X / 2) (3 * X / 2); constructor <;> linarith))
  change dist ((((Finset.range (N + 1)).filter P).card : ℝ) / X) (3 / 4) < ε
  apply lt_of_lt_of_le _ (min_le_left ε (1 / 2))
  rw [Real.dist_eq, abs_sub_lt_iff]
  have gap : 0 < h ^ 2 := by positivity
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hx, ← mul_lt_mul_iff_right₀ hh]
    dsimp only [h, X, P, a, t] at *
    linear_combination hi + e₀.1 + e₂.2 + (3 / 8) * gap
  · rw [sub_lt_comm, lt_div_iff₀ hx, ← mul_lt_mul_iff_right₀ hh]
    dsimp only [h, X, P, a, t] at *
    linear_combination lo + e₀.1 + e₁.2 + (3 / 8) * gap

end OMA.R_arxiv_2007_03664_R1_H1_R1
