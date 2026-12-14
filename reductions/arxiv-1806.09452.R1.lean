import OMAStatements.S_arxiv_1806_09452

/-!
# Minimum-Degree and Density-Regime Reduction for `arxiv-1806.09452`

Decomposes the proper connection conjecture `pc(G) ≤ 2` (`k = 2, δ ≥ 3`) into three regimes
where the piecewise binomial size threshold simplifies cleanly:
- `H1`: minimum degree `δ = 3` (`m = 1`), with simplified bound `choose (n - 9) 2 + 16 ≤ |E(G)|`,
- `H2`: dense regime `4 ≤ δ` and `n ≤ 3 (δ + 1)`, with bound `3 * choose (δ + 1) 2 + 4 ≤ |E(G)|`,
- `H3`: large-order regime `4 ≤ δ` and `3 (δ + 1) < n`, with bound
  `choose (n - 3 (δ + 1)) 2 + 3 * choose (δ + 1) 2 + 4 ≤ |E(G)|`.
-/

open SimpleGraph OMA.S_arxiv_1806_09452

namespace OMA.R_arxiv_1806_09452_R1

/-- Minimum degree `δ = 3` case (`m = 1`), simplified edge bound `choose (n - 9) 2 + 16 ≤ |E(G)|`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.minDegree = 3 →
    Nat.choose (n - 9) 2 + 16 ≤ G.edgeFinset.card →
    ProperConnectionLE2 G

/-- Dense `δ ≥ 4` case (`n ≤ 3 (δ + 1)`), where the first binomial term vanishes. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 4 ≤ G.minDegree → n ≤ 3 * (G.minDegree + 1) →
    3 * Nat.choose (G.minDegree + 1) 2 + 4 ≤ G.edgeFinset.card →
    ProperConnectionLE2 G

/-- Large-order `δ ≥ 4` case (`3 (δ + 1) < n`). -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 4 ≤ G.minDegree → 3 * (G.minDegree + 1) < n →
    Nat.choose (n - 3 * (G.minDegree + 1)) 2 + 3 * Nat.choose (G.minDegree + 1) 2 + 4 ≤
      G.edgeFinset.card →
    ProperConnectionLE2 G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1806_09452.main := by
  intro h1 h2 h3 n G _ hconn hδ hedge
  by_cases hδ3 : G.minDegree = 3
  · dsimp only at hedge
    rw [hδ3] at hedge
    simp only [↓reduceIte] at hedge
    have hedge' : Nat.choose (n - 9) 2 + 16 ≤ G.edgeFinset.card := by
      have hsub : n - 1 - (3 - 1) * (3 + 1) = n - 9 := by omega
      have hval : (3 - 1) * Nat.choose (3 + 1) 2 + 4 = 16 := by decide
      rw [hsub] at hedge
      omega
    exact h1 n G hconn hδ3 hedge'
  · have hδ4 : 4 ≤ G.minDegree := by omega
    dsimp only at hedge
    simp only [hδ3, ↓reduceIte, Nat.sub_zero] at hedge
    by_cases hn : n ≤ 3 * (G.minDegree + 1)
    · have hzero : Nat.choose (n - 3 * (G.minDegree + 1)) 2 = 0 := by
        rw [Nat.sub_eq_zero_of_le hn]
        rfl
      rw [hzero, zero_add] at hedge
      exact h2 n G hconn hδ4 hn hedge
    · push Not at hn
      exact h3 n G hconn hδ4 hn hedge

end OMA.R_arxiv_1806_09452_R1
