import FormalConjectures.ErdosProblems.«261»

/-!
# Reduction for Erdős Problem 261, Part (ii)

We unconditionally discharge `n = 4` using the explicit two-term Borwein–Loring identity
`4 / 2^4 = 5 / 2^5 + 6 / 2^6`, and split the remaining positive integers `n ≠ 4` by parity
into even (`H1`) and odd (`H2`).
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R2

private lemma case_four : Erdos261.Erdos261Prop 4 := by
  refine ⟨2, le_rfl, ![5, 6], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide
  · simp [Fin.sum_univ_two]
    norm_num

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 4 → Even n → Erdos261.Erdos261Prop n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → Erdos261.Erdos261Prop n

theorem main : H1 → H2 → type_of% @Erdos261.erdos_261.parts.ii := by
  intro h1 h2 n hn
  by_cases h4 : n = 4
  · subst h4
    exact case_four
  · rcases Nat.even_or_odd n with hev | hodd
    · exact h1 n hn h4 hev
    · exact h2 n hn hodd

end OMA.R_Erdos261_erdos_261_parts_ii_R2
