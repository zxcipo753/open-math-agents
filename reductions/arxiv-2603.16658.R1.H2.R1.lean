import OMAReductions.R_arxiv_2603_16658_R1

namespace OMA.R_arxiv_2603_16658_R1_H2_R1

open OMA.S_arxiv_2603_16658 MeasureTheory Filter Finset
open scoped Topology

/-- Test the momentum equation against the velocity times a dilated cutoff.
The contribution of the cutoff Laplacian disappears by sixth-power integrability. -/
def H1 : Prop :=
  ∀ (u : Space → Space) (p : Space → ℝ),
    (∀ i : Fin 3, FiniteEnergy (fun x => u x i)) → LocallyIntegrable p volume →
    (∀ φ : Space → ℝ, IsTest φ →
      (∫ x, ∑ j, u x j * coordDeriv j φ x) = 0 ∧
      ∀ i : Fin 3, (∫ x, -u x i * laplace φ x -
        (∑ j, u x i * u x j * coordDeriv j φ x) - p x * coordDeriv i φ x) = 0) →
    ∀ g : Fin 3 → Fin 3 → Space → ℝ,
    (∀ i j, MemLp (g i j) 2 volume ∧ ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, u x i * coordDeriv j φ x) = -(∫ x, g i j x * φ x)) →
    ∀ χ : Space → ℝ, IsTest χ → (∀ x, ‖x‖ ≤ 1 → χ x = 1) →
    let flux := fun n : ℕ =>
      ∫ x, ((∑ i, (u x i)^2) / 2 + p x) *
        ∑ j, u x j * coordDeriv j (fun y => χ ((n : ℝ)⁻¹ • y)) x
    Tendsto flux atTop (𝓝 (∑ i, ∑ j, ∫ x, (g i j x)^2))

/-- Only a one-sided bound along arbitrarily large scales for one cutoff is needed. -/
def H2 : Prop :=
  ∀ (u : Space → Space) (p : Space → ℝ),
    (∀ i : Fin 3, FiniteEnergy (fun x => u x i)) → LocallyIntegrable p volume →
    (∀ φ : Space → ℝ, IsTest φ →
      (∫ x, ∑ j, u x j * coordDeriv j φ x) = 0 ∧
      ∀ i : Fin 3, (∫ x, -u x i * laplace φ x -
        (∑ j, u x i * u x j * coordDeriv j φ x) - p x * coordDeriv i φ x) = 0) →
    ∃ χ : Space → ℝ, IsTest χ ∧ (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧
    let flux := fun n : ℕ =>
      ∫ x, ((∑ i, (u x i)^2) / 2 + p x) *
        ∑ j, u x j * coordDeriv j (fun y => χ ((n : ℝ)⁻¹ • y)) x
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, flux n < ε

/-- A function in L⁶ with zero distributional gradient vanishes. -/
def H3 : Prop :=
  ∀ f : Space → ℝ, MemLp f 6 volume →
    (∀ j : Fin 3, ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, f x * coordDeriv j φ x) = 0) → ∀ᵐ x ∂volume, f x = 0

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_16658_R1.H2 := by
  intro energy small rigid u p hu hp weak
  choose g hg using fun i j => (hu i).2 j
  obtain ⟨χ,ht,hχ,hs⟩ := small u p hu hp weak
  have lim := energy u p hu hp weak g hg χ ht hχ
  let E := fun i j => ∫ x, (g i j x)^2
  have nonneg (i j : Fin 3) : 0 ≤ E i j := integral_nonneg fun _ => sq_nonneg _
  have bound : (∑ i, ∑ j, E i j) ≤ 0 := by
    by_contra! h
    obtain ⟨ε,hε,hlt⟩ := exists_between h
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (lt_mem_nhds hlt))
    obtain ⟨n,hn,smalln⟩ := hs ε hε N
    exact (not_lt_of_ge (hN n hn).le) smalln
  have vanish (i : Fin 3) : ∀ᵐ x ∂volume, u x i = 0 := by
    apply rigid _ (hu i).1
    intro j φ hφ
    have le : E i j ≤ ∑ a, ∑ b, E a b := by
      refine (single_le_sum (f := E i) (fun b _ => nonneg i b) (mem_univ j)).trans ?_
      exact single_le_sum (f := fun a => ∑ b, E a b)
        (fun a _ => sum_nonneg fun b _ => nonneg a b) (mem_univ i)
    have hz := le_antisymm (le.trans bound) (nonneg i j)
    have ha := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg (g i j x)) (hg i j).1.integrable_sq).mp hz
    rw [(hg i j).2 φ hφ, neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with x hx
    have hx' : (g i j x)^2 = 0 := hx
    simp [sq_eq_zero_iff.mp hx']
  filter_upwards [ae_all_iff.mpr vanish] with x hx
  exact funext hx

end OMA.R_arxiv_2603_16658_R1_H2_R1
