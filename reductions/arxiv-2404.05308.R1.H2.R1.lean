import OMAReductions.R_arxiv_2404_05308_R1

/-!
# A diagram recurrence for full twists

Choose the representative realizing the least meridian count before twisting.
It suffices to control one extra twist in a compatible family of regular
diagrams. No member of that family needs to minimize the crossing number.
-/

namespace OMA.R_arxiv_2404_05308_R1_H2_R1

open Filter Set OMA.S_arxiv_2404_05308

/-- Transport a diagram isotopy back along a twisted solid-torus isotopy. -/
def H1 : Prop :=
  ∀ K L D : Knot, IsotopicIn axisComplement K L → ∀ n : ℕ,
    IsotopicIn univ (twist n ∘ L) D → IsotopicIn univ (twist n ∘ K) D

/-- Insert one full twist on the transverse strands of a fixed representative. -/
def H2 : Prop :=
  ∀ L : Knot, IsSmoothKnot L → (∀ z : Circle, L z ∈ axisComplement) →
    (∀ t : ℝ, L (Circle.exp t) ∈ meridianInterior →
      deriv (fun s : ℝ ↦ (lift L s).2.im) t ≠ 0) →
    (L ⁻¹' meridianInterior).Finite →
    let m := (L ⁻¹' meridianInterior).ncard
    2 ≤ m → ∃ D : ℕ → Knot, ∀ n : ℕ,
      IsotopicIn univ (twist n ∘ L) (D n) ∧
      (∀ z : Circle, (D n z).val.1.re ≠ 1) ∧
      IsRegularProjection (diagramProjection ∘ D n) ∧
      (crossingPoints (diagramProjection ∘ D (n + 1))).ncard ≤
        (crossingPoints (diagramProjection ∘ D n)).ncard + m * (m - 1)

theorem main : H1 → H2 → OMA.R_arxiv_2404_05308_R1.H2 := by
  intro transport insertTwist K _ _ hw b hb
  let S := {m : ℕ | ∃ L : Knot, IsotopicIn axisComplement K L ∧
    (∀ t : ℝ, L (Circle.exp t) ∈ meridianInterior →
      deriv (fun s : ℝ ↦ (lift L s).2.im) t ≠ 0) ∧
    (L ⁻¹' meridianInterior).Finite ∧ (L ⁻¹' meridianInterior).ncard = m}
  have hS : S.Nonempty := by
    by_contra h
    change 2 ≤ sInf S at hw
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hw
    omega
  have hm : wrappingNumber K ∈ S := Nat.sInf_mem hS
  obtain ⟨L, iso, trans, fin, he⟩ := hm
  obtain ⟨H, _, hL, _, smooth⟩ := (show IsotopicIn axisComplement K L from iso)
  have endpt := smooth 1 (right_mem_Icc.mpr zero_le_one)
  rw [hL] at endpt
  obtain ⟨D, hD⟩ := insertTwist L endpt.1 endpt.2 trans fin (he.symm ▸ hw)
  let C := fun n => (crossingPoints (diagramProjection ∘ D n)).ncard
  let r := wrappingNumber K * (wrappingNumber K - 1)
  have bound (n : ℕ) : C n ≤ C 0 + n * r := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := (hD n).2.2.2
      rw [he] at step
      rw [Nat.succ_mul, ← add_assoc]
      exact step.trans (Nat.add_le_add_right ih r)
  have hr : (r : ℝ) < b := by
    unfold r
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    exact hb
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop ((C 0 : ℝ) / (b - r)))] with n hn hlarge
  have hmin : crossingNumber (twist n ∘ K) ≤ C n :=
    Nat.sInf_le ⟨D n, transport K L (D n) iso n (hD n).1,
      (hD n).2.1, (hD n).2.2.1, rfl⟩
  have hlin : (crossingNumber (twist n ∘ K) : ℝ) ≤ (C 0 : ℝ) + n * (r : ℝ) := by
    exact_mod_cast hmin.trans (bound n)
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).2
  have hgap := (div_lt_iff₀ (sub_pos.mpr hr)).1 hlarge
  linarith

end OMA.R_arxiv_2404_05308_R1_H2_R1
