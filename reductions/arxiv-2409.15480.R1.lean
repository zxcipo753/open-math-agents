import OMAStatements.S_arxiv_2409_15480

/-!
# Quadratic-Irrational Minimum & Isolation Reduction for `arxiv-2409.15480`

Splits the lowest-point conjecture for the `n`-Lagrange spectrum (`n ≥ 1`) into:
- `H1`: existence of a least element `a` of `lagrangeSpectrum n` that is a quadratic irrational
  `a = √q` (`q ∈ ℚ_{>0}`),
- `H2`: topological isolation of the minimum of `lagrangeSpectrum n`.
-/

open OMA.S_arxiv_2409_15480

namespace OMA.R_arxiv_2409_15480_R1

/-- Existence and quadratic irrationality of the minimum of the `n`-Lagrange spectrum. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ a : ℝ, IsLeast (lagrangeSpectrum n) a ∧
      Irrational a ∧ ∃ q : ℚ, 0 < q ∧ a = Real.sqrt (q : ℝ)

/-- Topological isolation of the least element of the `n`-Lagrange spectrum. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : ℝ, IsLeast (lagrangeSpectrum n) a →
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ lagrangeSpectrum n, |b - a| < ε → b = a

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2409_15480.main := by
  intro h1 h2 n hn
  obtain ⟨a, hleast, hirr, hsq⟩ := h1 n hn
  exact ⟨a, hleast, h2 n hn a hleast, hirr, hsq⟩

end OMA.R_arxiv_2409_15480_R1
