import OMAStatements.S_arxiv_2010_11023

/-!
Reduction R1 for `arxiv-2010.11023`.

Splits the local metric-dimension formula on `m × n` grids (`m, n ≥ 2`) by row count `m`:
* `H1`: two-row grids (`m = 2`);
* `H2`: larger grids (`m ≥ 3`).
-/

namespace OMA.R_arxiv_2010_11023_R1

open OMA.S_arxiv_2010_11023

/-- Local resolving-set minimum size formula on `2 × n` grids (`m = 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ e f : Vertex 2 n, 2 ≤ gridDistance e f →
      IsLeast {k : ℕ | ∃ S : Finset (Vertex 2 n), S.card = k ∧ Resolves e f S}
        (predictedDimension e f)

/-- Local resolving-set minimum size formula on `m × n` grids (`3 ≤ m`, `2 ≤ n`). -/
def H2 : Prop :=
  ∀ m n : ℕ, 3 ≤ m → 2 ≤ n →
    ∀ e f : Vertex m n, 2 ≤ gridDistance e f →
      IsLeast {k : ℕ | ∃ S : Finset (Vertex m n), S.card = k ∧ Resolves e f S}
        (predictedDimension e f)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_11023.main := by
  intro h1 h2 m n hm hn e f hd
  by_cases hm2 : m = 2
  · subst hm2
    exact h1 n hn e f hd
  · exact h2 m n (by omega) hn e f hd

end OMA.R_arxiv_2010_11023_R1
