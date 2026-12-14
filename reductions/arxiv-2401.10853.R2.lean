import OMAStatements.S_arxiv_2401_10853
import Mathlib

/-!
# Forbidden-Biclique and Pattern-Size Regime Split (arxiv-2401.10853)

Separates the induced bipartite Turán conjecture for `K_{s,s}`-free graphs into
low-biclique regimes (`s ≤ 2`, including `C_4`-free graphs), small bipartite patterns
(`3 ≤ s, h ≤ 4`), and general patterns (`3 ≤ s, 5 ≤ h`).
-/

namespace OMA.R_arxiv_2401_10853_R2

open SimpleGraph OMA.S_arxiv_2401_10853

/-- Low-biclique regime `s ∈ {1, 2}` (edgeless and `C_4`-free hosts). -/
def H1 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)), H.Connected → H.Colorable 2 →
    ∀ s : ℕ, 0 < s → s ≤ 2 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin s) (Fin s)).Free G →
        (¬ Nonempty (H ↪g G)) →
        (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H

/-- Higher biclique `3 ≤ s` with small bipartite patterns `h ≤ 4`. -/
def H2 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)), h ≤ 4 → H.Connected → H.Colorable 2 →
    ∀ s : ℕ, 3 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin s) (Fin s)).Free G →
        (¬ Nonempty (H ↪g G)) →
        (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H

/-- General regime `3 ≤ s` and `5 ≤ h`. -/
def H3 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)), 5 ≤ h → H.Connected → H.Colorable 2 →
    ∀ s : ℕ, 3 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin s) (Fin s)).Free G →
        (¬ Nonempty (H ↪g G)) →
        (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2401_10853.main := by
  intro h1 h2 h3 h H hconn hcol s hs
  by_cases hs2 : s ≤ 2
  · exact h1 h H hconn hcol s hs hs2
  · by_cases hh4 : h ≤ 4
    · exact h2 h H hh4 hconn hcol s (by omega)
    · exact h3 h H (by omega) hconn hcol s (by omega)

end OMA.R_arxiv_2401_10853_R2
