import OMAStatements.S_arxiv_2109_03767

namespace OMA.R_arxiv_2109_03767_R2

open OMA.S_arxiv_2109_03767
open Filter Asymptotics

def H1 : Prop :=
  (fun h : ℕ => R 3 h) =Θ[atTop]
    (fun h : ℕ => (h : ℝ) ^ ((3 - 1) / 2) * Real.log h ^ ((3 + 1) / 2))

def H2 : Prop :=
  ∀ k : ℕ, Odd k → 5 ≤ k →
    (fun h : ℕ => R k h) =Θ[atTop]
      (fun h : ℕ => (h : ℝ) ^ ((k - 1) / 2) * Real.log h ^ ((k + 1) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2109_03767.main := by
  intro hk3 hk5 k hodd hk
  by_cases h3 : k = 3
  · subst h3
    exact hk3
  · rcases hodd with ⟨m, hm⟩
    exact hk5 k ⟨m, hm⟩ (by omega)

end OMA.R_arxiv_2109_03767_R2
