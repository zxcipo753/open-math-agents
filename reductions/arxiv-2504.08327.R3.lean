import OMAStatements.S_arxiv_2504_08327

namespace OMA.R_arxiv_2504_08327_R3

open OMA.S_arxiv_2504_08327

/-- 4-colorability for even-order one-crossing graphs with n >= 5. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → Even n → NoSeparatingTriangles G →
    ∀ v : Fin 4 ↪ Fin n, HasOneCrossing G v →
      (∀ w : Fin n, (∀ i, v i ≠ w) → 5 ≤ Nat.card (G.neighborSet w)) →
      ∃ c : Fin n → Fin 4, ∀ a b, G.Adj a b → c a ≠ c b

/-- 4-colorability for odd-order one-crossing graphs with n >= 5. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → Odd n → NoSeparatingTriangles G →
    ∀ v : Fin 4 ↪ Fin n, HasOneCrossing G v →
      (∀ w : Fin n, (∀ i, v i ≠ w) → 5 ≤ Nat.card (G.neighborSet w)) →
      ∃ c : Fin n → Fin 4, ∀ a b, G.Adj a b → c a ≠ c b

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_08327.main := by
  intro h1 h2 n G htri v hcr hdeg
  by_cases hn : n ≤ 4
  · refine ⟨fun i => ⟨i.val, by omega⟩, fun a b hab heq => ?_⟩
    exact G.ne_of_adj hab (Fin.ext (by simpa using congrArg Fin.val heq))
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n G (by omega) he htri v hcr hdeg
    · exact h2 n G (by omega) ho htri v hcr hdeg

end OMA.R_arxiv_2504_08327_R3
