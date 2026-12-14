import OMAStatements.S_arxiv_1905_08210

/-!
# Reduction for arXiv:1905.08210

We split the positive-semidefinite graphon homomorphism density conjecture `nrm g ^ e(G) ≤ t G g`
by vertex order:
* `H1`: small graphs `n ≤ 3` (including empty, edge, path, and triangle graphs),
* `H2`: graphs with `4 ≤ n` vertices.
-/

namespace OMA.R_arxiv_1905_08210_R2

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 3 → ∀ (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ),
    Measurable (fun p : unitInterval × unitInterval => g p.1 p.2) →
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
    (∃ M : ℝ, ∀ x y, |g x y| ≤ M) →
    OMA.S_arxiv_1905_08210.NonnegSpectrum g →
    OMA.S_arxiv_1905_08210.nrm g ^ (OMA.S_arxiv_1905_08210.edgePairs G).card ≤
      OMA.S_arxiv_1905_08210.t G g

def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ),
    Measurable (fun p : unitInterval × unitInterval => g p.1 p.2) →
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
    (∃ M : ℝ, ∀ x y, |g x y| ≤ M) →
    OMA.S_arxiv_1905_08210.NonnegSpectrum g →
    OMA.S_arxiv_1905_08210.nrm g ^ (OMA.S_arxiv_1905_08210.edgePairs G).card ≤
      OMA.S_arxiv_1905_08210.t G g

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_08210.main := by
  intro h1 h2 n G g hmeas hnn hsym hbdd hpsd
  by_cases hn : n ≤ 3
  · exact h1 n hn G g hmeas hnn hsym hbdd hpsd
  · exact h2 n (by omega) G g hmeas hnn hsym hbdd hpsd

end OMA.R_arxiv_1905_08210_R2
