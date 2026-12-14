import OMAStatements.S_arxiv_2610_26409

namespace OMA.R_arxiv_2610_26409_R2

open OMA.S_arxiv_2610_26409
open FirstOrder FirstOrder.Language

def H1 : Prop :=
  ∀ (n : ℕ) (R : Set (Fin n → ℕ)),
    (∀ X : Set (Fin 1 → ℕ), DefExp 2 n R X → DefBase 2 X) → DefBase 2 R

def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (n : ℕ) (R : Set (Fin n → ℕ)),
    (∀ X : Set (Fin 1 → ℕ), DefExp k n R X → DefBase k X) → DefBase k R

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_26409.main := by
  intro hk2 hk3 k hk n R hR
  by_cases h2 : k = 2
  · subst h2
    exact hk2 n R hR
  · exact hk3 k (by omega) n R hR

end OMA.R_arxiv_2610_26409_R2
