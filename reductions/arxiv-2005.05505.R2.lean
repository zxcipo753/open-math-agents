import OMAStatements.S_arxiv_2005_05505

/-!
# Reduction for arXiv:2005.05505

We unconditionally prove that the empty pattern `[]` is unavoidable (it occurs at position `0`
in every infinite word), discharging `p = []` vacuously. Remaining nonempty avoidable
palindromes are split by length parity:
* `H1`: even-length nonempty avoidable palindromes,
* `H2`: odd-length avoidable palindromes.
-/

namespace OMA.R_arxiv_2005_05505_R2

private lemma not_avoidable_nil : ¬ OMA.S_arxiv_2005_05505.Avoidable [] := by
  rintro ⟨k, w, hno⟩
  apply hno
  refine ⟨fun _ => [], by simp, 0, ?_⟩
  simp

def H1 : Prop :=
  ∀ p : List ℕ, p ≠ [] → Even p.length → p.reverse = p →
    OMA.S_arxiv_2005_05505.Avoidable p → OMA.S_arxiv_2005_05505.KAvoidable 4 p

def H2 : Prop :=
  ∀ p : List ℕ, Odd p.length → p.reverse = p →
    OMA.S_arxiv_2005_05505.Avoidable p → OMA.S_arxiv_2005_05505.KAvoidable 4 p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2005_05505.main := by
  intro h1 h2 p hpal hav
  by_cases hp : p = []
  · subst hp
    exact False.elim (not_avoidable_nil hav)
  · rcases Nat.even_or_odd p.length with hev | hodd
    · exact h1 p hp hev hpal hav
    · exact h2 p hodd hpal hav

end OMA.R_arxiv_2005_05505_R2
