import OMAStatements.S_arxiv_1911_05456

/-!
# Reduction for arXiv:1911.05456

We decouple the Ramanujan-type generalized trinomial series identity `HasSum f S` via
`Summable.hasSum_iff` into:
* `H1`: summability (convergence) of the series,
* `H2`: exact closed-form evaluation `∑' k, f k = 6795 * √5 / π`.
-/

namespace OMA.R_arxiv_1911_05456_R1

def H1 : Prop :=
  Summable (fun k : ℕ => (39480 * (k : ℝ) + 7321) / (-29700 : ℝ) ^ k *
    (OMA.S_arxiv_1911_05456.T 14 1 k : ℝ) * (OMA.S_arxiv_1911_05456.T 11 (-11) k : ℝ) ^ 2)

def H2 : Prop :=
  (∑' k : ℕ, (39480 * (k : ℝ) + 7321) / (-29700 : ℝ) ^ k *
    (OMA.S_arxiv_1911_05456.T 14 1 k : ℝ) * (OMA.S_arxiv_1911_05456.T 11 (-11) k : ℝ) ^ 2) =
    6795 * Real.sqrt 5 / Real.pi

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_05456.main := by
  intro h1 h2
  exact h1.hasSum_iff.mpr h2

end OMA.R_arxiv_1911_05456_R1
