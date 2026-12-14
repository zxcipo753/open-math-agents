import OMAStatements.S_arxiv_2610_34772

namespace OMA.R_arxiv_2610_34772_R2

open OMA.S_arxiv_2610_34772
open scoped BigOperators

def H1 : Prop :=
  ∀ (μ : YoungDiagram),
    let n := μ.card
    ∃ (a : n.Partition → Coeff) (b : n.Partition → Polynomial ℕ),
      modified μ 1 =
        (∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (a ν) * MvPolynomial.psumPart (Fin n) Coeff ν) ∧
      (∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (a ν * plethysticFactor 1 ν) *
        MvPolynomial.psumPart (Fin n) Coeff ν) =
        MvPolynomial.C (σ := Fin n) ((q - 1) ^ n) *
          ∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (coefficientValue (b ν)) *
            MvPolynomial.esymmPart (Fin n) Coeff ν

def H2 : Prop :=
  ∀ (μ : YoungDiagram) (k : ℕ), 2 ≤ k →
    let n := μ.card
    ∃ (a : n.Partition → Coeff) (b : n.Partition → Polynomial ℕ),
      modified μ k =
        (∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (a ν) * MvPolynomial.psumPart (Fin n) Coeff ν) ∧
      (∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (a ν * plethysticFactor k ν) *
        MvPolynomial.psumPart (Fin n) Coeff ν) =
        MvPolynomial.C (σ := Fin n) ((q - 1) ^ n) *
          ∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (coefficientValue (b ν)) *
            MvPolynomial.esymmPart (Fin n) Coeff ν

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_34772.main := by
  intro hk1 hk2 μ k hk
  dsimp only [H1, H2] at hk1 hk2
  dsimp only
  by_cases h1 : k = 1
  · subst h1
    exact hk1 μ
  · exact hk2 μ k (by omega)

end OMA.R_arxiv_2610_34772_R2
