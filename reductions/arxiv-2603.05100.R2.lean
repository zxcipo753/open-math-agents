import OMAStatements.S_arxiv_2603_05100

/-!
Reduction R2 for `arxiv-2603.05100`.

Splits non-existence of non-complete minimally `t`-tough chordal graphs (`t > 1`) by vertex-count
parity:
* `H1`: chordal graphs of even order `n`;
* `H2`: chordal graphs of odd order `n`.
-/

namespace OMA.R_arxiv_2603_05100_R2

open OMA.S_arxiv_2603_05100

/-- No non-complete even-order chordal graph is minimally `t`-tough for `t > 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (G : SimpleGraph (Fin n)) (t : ℚ),
    G ≠ ⊤ → Chordal G → 1 < t → ¬ MinimallyTough G t

/-- No non-complete odd-order chordal graph is minimally `t`-tough for `t > 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (G : SimpleGraph (Fin n)) (t : ℚ),
    G ≠ ⊤ → Chordal G → 1 < t → ¬ MinimallyTough G t

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_05100.main := by
  intro h1 h2 n G t hne hch ht
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hev G t hne hch ht
  · exact h2 n hodd G t hne hch ht

end OMA.R_arxiv_2603_05100_R2
