import OMAStatements.S_arxiv_1911_12345

namespace OMA.R_arxiv_1911_12345_R2

open OMA.S_arxiv_1911_12345
open MvPolynomial

def H1 : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] (G : SimpleGraph V), IsPerfectGraph G →
    IsGeneratedByQuadraticBinomials (toricIdeal K G) →
      ¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G

def H2 : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] (G : SimpleGraph V), IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
      IsGeneratedByQuadraticBinomials (toricIdeal K G)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_12345.main := by
  intro hmp hmpr K _ V _ G hperf
  exact ⟨hmp K V G hperf, hmpr K V G hperf⟩

end OMA.R_arxiv_1911_12345_R2
