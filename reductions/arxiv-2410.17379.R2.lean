import OMAStatements.S_arxiv_2410_17379
import Mathlib

/-!
# Even-vs-Odd Dimension Split of Two-Circulant ETF Existence (arxiv-2410.17379)

Splits existence of a two-circulant equiangular tight frame `IsETF (twoCirc v)` for `d ≥ 1`
into even dimensions `d ≥ 2` and odd dimensions `d ≥ 1`.
-/

namespace OMA.R_arxiv_2410_17379_R2

open OMA.S_arxiv_2410_17379

/-- Even dimensions `d ≥ 2`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → Even d → ∃ v : Fin 2 → Fin d → ℂ, IsETF (twoCirc v)

/-- Odd dimensions `d ≥ 1`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → Odd d → ∃ v : Fin 2 → Fin d → ℂ, IsETF (twoCirc v)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_17379.main := by
  intro h1 h2 d hd
  rcases Nat.even_or_odd d with hev | hodd
  · exact h1 d (by obtain ⟨m, hm⟩ := hev; omega) hev
  · exact h2 d hd hodd

end OMA.R_arxiv_2410_17379_R2
