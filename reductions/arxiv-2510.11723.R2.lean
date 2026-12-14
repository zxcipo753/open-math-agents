import OMAStatements.S_arxiv_2510_11723

namespace OMA.R_arxiv_2510_11723_R2

open OMA.S_arxiv_2510_11723
open Filter
open scoped Topology

def H1 : Prop :=
  ∀ (p q x : ℕ), 0 < q → q < p → p % 2 = 0 → p.Coprime q → 0 < x →
    ∀ (k : ℕ) (residue : Fin (q ^ k)),
      Tendsto (fun N : ℕ => (visits p q x k N residue : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / ((q ^ k : ℕ) : ℝ)))

def H2 : Prop :=
  ∀ (p q x : ℕ), 0 < q → q < p → p % 2 = 1 → p.Coprime q → 0 < x →
    ∀ (k : ℕ) (residue : Fin (q ^ k)),
      Tendsto (fun N : ℕ => (visits p q x k N residue : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / ((q ^ k : ℕ) : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_11723.main := by
  intro hev hodd p q x hq hqp hcop hx k residue
  by_cases hp : p % 2 = 0
  · exact hev p q x hq hqp hp hcop hx k residue
  · exact hodd p q x hq hqp (by omega) hcop hx k residue

end OMA.R_arxiv_2510_11723_R2
