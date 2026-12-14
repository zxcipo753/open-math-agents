import OMAStatements.S_arxiv_2012_06160

/-!
# Reduction for arXiv:2012.06160

We split the rational-point classification on the odd-degree symmetric curves `C_d`
(`monomialSum d x y z = 0`) cleanly at the genus-1 boundary:
* `H1`: the cubic curve `d = 3`,
* `H2`: higher-genus odd curves `5 ≤ d`.
-/

namespace OMA.R_arxiv_2012_06160_R2

def H1 : Prop :=
  ∀ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
    OMA.S_arxiv_2012_06160.monomialSum 3 x y z = 0 →
    (z = 0 ∧ x + y = 0) ∨ (y = 0 ∧ x + z = 0) ∨ (x = 0 ∧ y + z = 0)

def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → Odd d → ∀ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
    OMA.S_arxiv_2012_06160.monomialSum d x y z = 0 →
    (z = 0 ∧ x + y = 0) ∨ (y = 0 ∧ x + z = 0) ∨ (x = 0 ∧ y + z = 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2012_06160.main := by
  intro h1 h2 d hd hodd x y z hne hzero
  by_cases hd3 : d = 3
  · subst hd3
    exact h1 x y z hne hzero
  · obtain ⟨k, hk⟩ := hodd
    have hd5 : 5 ≤ d := by omega
    exact h2 d hd5 ⟨k, hk⟩ x y z hne hzero

end OMA.R_arxiv_2012_06160_R2
