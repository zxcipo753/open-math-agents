import OMAStatements.S_arxiv_2610_38819
import Mathlib

/-!
# Point-Line Cardinality Trichotomy for Flag-Transitive Thick GQs (arxiv-2610.38819)

Partitions finite thick flag-transitive generalized quadrangles into three geometric
parameter regimes according to whether `|P| < |L|`, `|P| = |L|` (equal-parameter `s = t`),
or `|L| < |P|`.
-/

namespace OMA.R_arxiv_2610_38819_R2

open OMA.S_arxiv_2610_38819

/-- Asymmetric regime with strictly fewer points than lines (`|P| < |L|`). -/
def H1 : Prop :=
  ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop),
    Nat.card P < Nat.card L → IsThickGQ I → HasFlagTransitiveGroup I →
      IsClassical I ∨ IsSporadic I ∨
        IsClassical (Function.swap I) ∨ IsSporadic (Function.swap I)

/-- Balanced-parameter regime (`|P| = |L|`). -/
def H2 : Prop :=
  ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop),
    Nat.card P = Nat.card L → IsThickGQ I → HasFlagTransitiveGroup I →
      IsClassical I ∨ IsSporadic I ∨
        IsClassical (Function.swap I) ∨ IsSporadic (Function.swap I)

/-- Asymmetric regime with strictly fewer lines than points (`|L| < |P|`). -/
def H3 : Prop :=
  ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop),
    Nat.card L < Nat.card P → IsThickGQ I → HasFlagTransitiveGroup I →
      IsClassical I ∨ IsSporadic I ∨
        IsClassical (Function.swap I) ∨ IsSporadic (Function.swap I)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_38819.main := by
  intro h1 h2 h3 P L _ _ I hthick hft
  rcases lt_trichotomy (Nat.card P) (Nat.card L) with hlt | heq | hgt
  · exact h1 P L I hlt hthick hft
  · exact h2 P L I heq hthick hft
  · exact h3 P L I hgt hthick hft

end OMA.R_arxiv_2610_38819_R2
