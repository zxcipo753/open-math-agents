import OMAStatements.S_arxiv_2107_06974

/-!
Reduction R1 for `arxiv-2107.06974`.

Splits the asymptotic scaling `guaranteedLength r n = Θ(n^(r/(2r-1)))` (`r ≥ 2`) into:
* `H1`: base case `r = 2` (`Θ(n^(2/3))`);
* `H2`: higher parameters `r ≥ 3`.
-/

namespace OMA.R_arxiv_2107_06974_R2

open OMA.S_arxiv_2107_06974

/-- Asymptotic scaling `guaranteedLength 2 n = Θ(n^(2/3))` (`r = 2`). -/
def H1 : Prop :=
  Asymptotics.IsTheta Filter.atTop
    (fun n : ℕ => (guaranteedLength 2 n : ℝ))
    (fun n : ℕ => (n : ℝ) ^ (((2 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) - 1)))

/-- Asymptotic scaling `guaranteedLength r n = Θ(n^(r/(2r-1)))` for `r ≥ 3`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (guaranteedLength r n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_06974.main := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h1
  · exact h2 r (by omega)

end OMA.R_arxiv_2107_06974_R2
