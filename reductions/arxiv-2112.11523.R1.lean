import OMAStatements.S_arxiv_2112_11523

namespace OMA.R_arxiv_2112_11523_R1

open OMA.S_arxiv_2112_11523

/-- A dimension-dependent finite upper bound suffices to make the
infimum range nonempty. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
        ∀ (C : Set X) (f : C → Z), LipschitzWith 1 f →
          ∃ F : X → Z, LipschitzWith L.toNNReal F ∧ ∀ x : X, ∀ hx : x ∈ C, F x = f ⟨x, hx⟩

/-- Finite weighted network obstruction. Boundary values are nonexpanding,
but every filling incurs a large total weighted edge length in the target.
No regularity is required of the filling. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      0 < Module.finrank ℝ X → ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : CompleteSpace Z)
        (m : ℕ) (p : Fin m → X) (C : Set X) (f : C → Z)
        (w : Fin m × Fin m → ℝ),
        LipschitzWith 1 f ∧ (∀ e, 0 ≤ w e) ∧
        (∑ e, w e * dist (p e.1) (p e.2)) = 1 ∧
        ∀ y : Fin m → Z, (∀ i, ∀ h : p i ∈ C, y i = f ⟨p i, h⟩) →
          (Module.finrank ℝ X : ℝ) ^ c ≤ ∑ e, w e * dist (y e.1) (y e.2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2112_11523.main := by
  rintro upper ⟨c, hc, network⟩
  refine ⟨c, hc, ?_⟩
  rintro n X _ _ _ rfl
  unfold extModulus
  apply le_csInf (upper X)
  rintro L ⟨hl, extend⟩
  by_cases hd : 0 < Module.finrank ℝ X
  case neg =>
    rw [Nat.eq_zero_of_not_pos hd, Nat.cast_zero, Real.zero_rpow hc.ne']
    exact zero_le_one.trans hl
  obtain ⟨Z, _, _, _, m, p, C, f, w, hf, hw, unit, cost⟩ := network X hd
  obtain ⟨F, hF, agree⟩ := extend Z C f hf
  refine (cost (F ∘ p) (fun i h => agree _ h)).trans ?_
  calc
    _ ≤ ∑ e, L * (w e * dist (p e.1) (p e.2)) := by
      apply Finset.sum_le_sum
      intro e _
      have h := hF.dist_le_mul (p e.1) (p e.2)
      have hl0 : 0 ≤ L := zero_le_one.trans hl
      rw [Real.coe_toNNReal L hl0] at h
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (hw e)
    _ = L := by rw [← Finset.mul_sum, unit, mul_one]

end OMA.R_arxiv_2112_11523_R1
