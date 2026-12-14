import FormalConjectures.ErdosProblems.«642»

/-!
# Reduction for Erdős Problem 642

We unconditionally reduce `(fun n => (maxEdges n : ℝ)) =O[atTop] (fun n => (n : ℝ))`
via nonnegativity to linear upper bounds along even (`H1`) and odd (`H2`) vertex counts `n`.
-/

namespace OMA.R_Erdos642_erdos_642_R3

open Filter

def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Even n → (Erdos642.maxEdges n : ℝ) ≤ C * (n : ℝ)

def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Odd n → (Erdos642.maxEdges n : ℝ) ≤ C * (n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos642.erdos_642 := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C1 C2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rcases Nat.even_or_odd n with hev | hodd
  · exact le_trans (hn1 hev) (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (Nat.cast_nonneg n))
  · exact le_trans (hn2 hodd) (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Nat.cast_nonneg n))

end OMA.R_Erdos642_erdos_642_R3
