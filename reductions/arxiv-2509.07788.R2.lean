import OMAStatements.S_arxiv_2509_07788

namespace OMA.R_arxiv_2509_07788_R2

open OMA.S_arxiv_2509_07788

def H1 : Prop :=
  RiemannHypothesis →
    ∀ k : ℕ, 0 < k → k % 2 = 0 →
      Filter.Tendsto (fun T : ℝ => moment T k / predicted T k)
        Filter.atTop (nhds (1 : ℂ))

def H2 : Prop :=
  RiemannHypothesis →
    ∀ k : ℕ, 0 < k → k % 2 = 1 →
      Filter.Tendsto (fun T : ℝ => moment T k / predicted T k)
        Filter.atTop (nhds (1 : ℂ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_07788.main := by
  intro hev hodd hRH k hk
  by_cases hp : k % 2 = 0
  · exact hev hRH k hk hp
  · exact hodd hRH k hk (by omega)

end OMA.R_arxiv_2509_07788_R2
