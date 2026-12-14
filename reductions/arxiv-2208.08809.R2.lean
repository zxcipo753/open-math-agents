import OMAStatements.S_arxiv_2208_08809

namespace OMA.R_arxiv_2208_08809_R2

open OMA.S_arxiv_2208_08809
open Classical

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 0 → G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 2 = 1 → G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) → colDeg G c b u ≠ colDeg G c b v

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_08809.main := by
  intro hev hodd n G hconn hne
  by_cases hp : n % 2 = 0
  · exact hev n G hp hconn hne
  · exact hodd n G (by omega) hconn hne

end OMA.R_arxiv_2208_08809_R2
