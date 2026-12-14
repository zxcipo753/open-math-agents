import OMAStatements.S_arxiv_2510_11723

namespace OMA.R_arxiv_2510_11723_R3

open Filter OMA.S_arxiv_2510_11723
open scoped Topology

/-- Equidistribution modulo q (k = 1) along the ceiling-step orbit. -/
def H1 : Prop :=
  ∀ (p q x : ℕ), 0 < q → q < p → p.Coprime q → 0 < x →
    ∀ (residue : Fin (q ^ 1)),
      Tendsto (fun N : ℕ => (visits p q x 1 N residue : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / ((q ^ 1 : ℕ) : ℝ)))

/-- Equidistribution modulo q^k (k >= 2) along the ceiling-step orbit. -/
def H2 : Prop :=
  ∀ (p q x : ℕ), 0 < q → q < p → p.Coprime q → 0 < x →
    ∀ (k : ℕ) (residue : Fin (q ^ k)), 2 ≤ k →
      Tendsto (fun N : ℕ => (visits p q x k N residue : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / ((q ^ k : ℕ) : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_11723.main := by
  intro h1 h2 p q x hq hqp hcop hx k residue
  by_cases hk0 : k = 0
  · subst hk0
    have hres : residue.val = 0 := by
      have hlt := residue.isLt
      simp at hlt
      omega
    have hvis : ∀ N : ℕ, visits p q x 0 N residue = N := by
      intro N
      simp [visits, hres, Nat.mod_one]
    have hlim : (1 / ((q ^ 0 : ℕ) : ℝ)) = 1 := by simp
    rw [hlim]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hvis N, div_self hN0]
  · by_cases hk1 : k = 1
    · subst hk1
      exact h1 p q x hq hqp hcop hx residue
    · exact h2 p q x hq hqp hcop hx k residue (by omega)

end OMA.R_arxiv_2510_11723_R3
