import OMAStatements.S_arxiv_2504_08327

namespace OMA.R_arxiv_2504_08327_R2

open OMA.S_arxiv_2504_08327

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 0 → NoSeparatingTriangles G →
    ∀ v : Fin 4 ↪ Fin n, HasOneCrossing G v →
      (∀ w : Fin n, (∀ i, v i ≠ w) → 5 ≤ Nat.card (G.neighborSet w)) →
      ∃ c : Fin n → Fin 4, ∀ a b, G.Adj a b → c a ≠ c b

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 1 → NoSeparatingTriangles G →
    ∀ v : Fin 4 ↪ Fin n, HasOneCrossing G v →
      (∀ w : Fin n, (∀ i, v i ≠ w) → 5 ≤ Nat.card (G.neighborSet w)) →
      ∃ c : Fin n → Fin 4, ∀ a b, G.Adj a b → c a ≠ c b

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_08327.main := by
  intro hev hodd n G htri v hcr hdeg
  by_cases hp : n % 2 = 0
  · exact hev n G hp htri v hcr hdeg
  · exact hodd n G (by omega) htri v hcr hdeg

end OMA.R_arxiv_2504_08327_R2
