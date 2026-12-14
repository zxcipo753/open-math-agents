import OMAStatements.S_arxiv_2404_03851

namespace OMA.R_arxiv_2404_03851_R2

open OMA.S_arxiv_2404_03851
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (d : ℕ), d % 2 = 0 →
    (Nat.card {f : Frequencies n d // IsAdmissible k f} : ℚ) =
      PowerSeries.coeff d (productSide d k)

def H2 : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (d : ℕ), d % 2 = 1 →
    (Nat.card {f : Frequencies n d // IsAdmissible k f} : ℚ) =
      PowerSeries.coeff d (productSide d k)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_03851.main := by
  intro hev hodd n k d
  by_cases hp : d % 2 = 0
  · exact hev n k d hp
  · exact hodd n k d (by omega)

end OMA.R_arxiv_2404_03851_R2
