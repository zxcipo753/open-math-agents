import FormalConjectures.ErdosProblems.«377»

/-!
# Reduction for Erdős Problem 377

We split the uniform upper bound on `sumInvPrimesNotDvdCentralBinom n` into even (`H1`)
and odd (`H2`) indices `n`, combining the uniform bounds via `max C1 C2`.
-/

namespace OMA.R_Erdos377_erdos_377_R2

def H1 : Prop :=
  ∃ C > (0 : ℝ), ∀ n : ℕ, Even n → Erdos377.sumInvPrimesNotDvdCentralBinom n ≤ C

def H2 : Prop :=
  ∃ C > (0 : ℝ), ∀ n : ℕ, Odd n → Erdos377.sumInvPrimesNotDvdCentralBinom n ≤ C

theorem main : H1 → H2 → type_of% @Erdos377.erdos_377 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left C1 C2), fun n => ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · exact le_trans (h1 n hev) (le_max_left C1 C2)
  · exact le_trans (h2 n hodd) (le_max_right C1 C2)

end OMA.R_Erdos377_erdos_377_R2
