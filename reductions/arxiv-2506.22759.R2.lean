import OMAStatements.S_arxiv_2506_22759

namespace OMA.R_arxiv_2506_22759_R2

open OMA.S_arxiv_2506_22759
open MeasureTheory

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ p : ℝ, 1 ≤ p → p < 2 * (m : ℝ) / ((m : ℝ) - 1) →
    ∀ A : ℕ → Set (Sph m), (∀ k, MeasurableSet (A k)) →
      IsLpLogvinenkoSeredaEigen m p A → TGCC m A

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ p : ℝ, 1 ≤ p → p < 2 * (m : ℝ) / ((m : ℝ) - 1) →
    ∀ A : ℕ → Set (Sph m), (∀ k, MeasurableSet (A k)) →
      TGCC m A → IsLpLogvinenkoSeredaEigen m p A

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_22759.main := by
  intro hmp hmpr m hm p hp1 hp2 A hA
  exact ⟨hmp m hm p hp1 hp2 A hA, hmpr m hm p hp1 hp2 A hA⟩

end OMA.R_arxiv_2506_22759_R2
