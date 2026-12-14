import OMAStatements.S_arxiv_2208_07418

/-!
# Reduction for arXiv:2208.07418

We split the non-constancy of nontrivial word maps with coefficients in `PSO r` (`4 ≤ r`)
at the triality rank `r = 4`:
* `H1`: rank `r = 4` (`PSO 4`),
* `H2`: higher ranks `5 ≤ r`.
-/

namespace OMA.R_arxiv_2208_07418_R2

def H1 : Prop :=
  ∀ (d : ℕ) (w : Monoid.Coprod (OMA.S_arxiv_2208_07418.PSO 4) (FreeGroup (Fin d))),
    w ∉ Set.range (Monoid.Coprod.inl : OMA.S_arxiv_2208_07418.PSO 4 →*
      Monoid.Coprod (OMA.S_arxiv_2208_07418.PSO 4) (FreeGroup (Fin d))) →
    ∃ x y : Fin d → OMA.S_arxiv_2208_07418.PSO 4,
      OMA.S_arxiv_2208_07418.wordMap w x ≠ OMA.S_arxiv_2208_07418.wordMap w y

def H2 : Prop :=
  ∀ (r d : ℕ), 5 ≤ r → ∀ w : Monoid.Coprod (OMA.S_arxiv_2208_07418.PSO r) (FreeGroup (Fin d)),
    w ∉ Set.range (Monoid.Coprod.inl : OMA.S_arxiv_2208_07418.PSO r →*
      Monoid.Coprod (OMA.S_arxiv_2208_07418.PSO r) (FreeGroup (Fin d))) →
    ∃ x y : Fin d → OMA.S_arxiv_2208_07418.PSO r,
      OMA.S_arxiv_2208_07418.wordMap w x ≠ OMA.S_arxiv_2208_07418.wordMap w y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_07418.main := by
  intro h1 h2 r d hr w hw
  by_cases hr4 : r = 4
  · subst hr4
    exact h1 d w hw
  · exact h2 r d (by omega) w hw

end OMA.R_arxiv_2208_07418_R2
