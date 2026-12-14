import OMAStatements.S_arxiv_1906_02538

/-!
# Reduction for arXiv:1906.02538

We decouple the conjecture on universal ternary diagonal quadratic forms over `p x + l`
into its two canonical assertions:
* `H1`: finiteness of the admissible prime-residue pairs `(p, l)`,
* `H2`: exact classification of ordered universal tuples `(p, l, a, b, c)` by `table`.
-/

namespace OMA.R_arxiv_1906_02538_R2

def H1 : Prop :=
  {q : ℕ × ℕ | q.1.Prime ∧ 1 ≤ q.2 ∧ q.2 < q.1 ∧
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ OMA.S_arxiv_1906_02538.IsUniversal q.1 q.2 a b c}.Finite

def H2 : Prop :=
  ∀ p l a b c : ℕ,
    (p.Prime ∧ 1 ≤ l ∧ l < p ∧ 0 < a ∧ a ≤ b ∧ b ≤ c ∧
      OMA.S_arxiv_1906_02538.IsUniversal p l a b c) ↔
    (p, l, a, b, c) ∈ OMA.S_arxiv_1906_02538.table

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_02538.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_1906_02538_R2
