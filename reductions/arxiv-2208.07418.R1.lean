import OMAStatements.S_arxiv_2208_07418

/-!
Reduction R1 for `arxiv-2208.07418`.

Splits non-constancy of word maps over `PSO r` (`r ≥ 4`) by parity of `r`:
* `H1`: even `r ≥ 4`;
* `H2`: odd `r ≥ 5`.
-/

namespace OMA.R_arxiv_2208_07418_R1

open OMA.S_arxiv_2208_07418

/-- Non-constancy of non-constant word maps over `PSO r` for even `r ≥ 4`. -/
def H1 : Prop :=
  ∀ (r d : ℕ), 4 ≤ r → Even r → ∀ w : Monoid.Coprod (PSO r) (FreeGroup (Fin d)),
    w ∉ Set.range (Monoid.Coprod.inl : PSO r →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) →
    ∃ x y : Fin d → PSO r, wordMap w x ≠ wordMap w y

/-- Non-constancy of non-constant word maps over `PSO r` for odd `r ≥ 5`. -/
def H2 : Prop :=
  ∀ (r d : ℕ), 4 ≤ r → Odd r → ∀ w : Monoid.Coprod (PSO r) (FreeGroup (Fin d)),
    w ∉ Set.range (Monoid.Coprod.inl : PSO r →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))) →
    ∃ x y : Fin d → PSO r, wordMap w x ≠ wordMap w y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_07418.main := by
  intro h1 h2 r d hr w hw
  rcases Nat.even_or_odd r with hev | hodd
  · exact h1 r d hr hev w hw
  · exact h2 r d hr hodd w hw

end OMA.R_arxiv_2208_07418_R1
