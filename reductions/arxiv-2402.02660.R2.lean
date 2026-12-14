import OMAStatements.S_arxiv_2402_02660

namespace OMA.R_arxiv_2402_02660_R2

open OMA.S_arxiv_2402_02660

/-- Transcendence of the nonnegative-index Stirling-Ramanujan (Bendersky-Adamchik) constants. -/
def H1 : Prop :=
  ∀ n : ℕ, Transcendental ℚ (nonnegativeConstant n)

/-- Transcendence of the Euler-Mascheroni constant (index -1). -/
def H2 : Prop :=
  Transcendental ℚ Real.eulerMascheroniConstant

/-- Transcendence of the Riemann zeta values at integers >= 2 (indices <= -2). -/
def H3 : Prop :=
  ∀ n : ℕ, Transcendental ℚ ((riemannZeta (n + 2 : ℂ)).re)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2402_02660.main := by
  intro h1 h2 h3 n
  cases n with
  | ofNat m => exact h1 m
  | negSucc m =>
    cases m with
    | zero => exact h2
    | succ k => exact h3 k

end OMA.R_arxiv_2402_02660_R2
