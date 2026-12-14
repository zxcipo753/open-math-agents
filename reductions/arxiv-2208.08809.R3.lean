import OMAStatements.S_arxiv_2208_08809

/-!
# Reduction for arXiv:2208.08809

We unconditionally discharge `n = 1` (since a simple graph on `Fin 1` has no edges, so any
coloring is vacuously locally irregular) and split remaining orders `n ≥ 2` by parity into
even (`H1`) and odd (`H2`) vertex counts.
-/

namespace OMA.R_arxiv_2208_08809_R3

private lemma case_one (G : SimpleGraph (Fin 1)) :
    ∃ c : Sym2 (Fin 1) → Fin 2 → Bool, ∀ u v : Fin 1, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
        OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v := by
  refine ⟨fun _ _ => false, fun u v hadj => ?_⟩
  have heq : u = v := Subsingleton.elim u v
  exact False.elim (G.loopless.irrefl u (heq ▸ hadj))

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
        OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v

def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → Odd n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
        OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_08809.main := by
  intro h1 h2 n G hconn hneK2
  by_cases hn0 : n = 0
  · subst hn0
    exact False.elim (Fin.elim0 (Classical.choice hconn.nonempty))
  · by_cases hn1 : n = 1
    · subst hn1
      exact case_one G
    · have hn2 : 2 ≤ n := by omega
      rcases Nat.even_or_odd n with hev | hodd
      · exact h1 n hn2 hev G hconn hneK2
      · exact h2 n hn2 hodd G hconn hneK2

end OMA.R_arxiv_2208_08809_R3
