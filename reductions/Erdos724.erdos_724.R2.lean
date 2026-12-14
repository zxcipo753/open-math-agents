import FormalConjectures.ErdosProblems.«724»

/-!
# Reduction for Erdős Problem 724

We split the `c * √n ≤ maxMOLS n` asymptotic lower bound by the parity of the order `n`
into even (`H1`) and odd (`H2`) orders, combining constants via `min`.
-/

namespace OMA.R_Erdos724_erdos_724_R2

open Filter

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even n → c * Real.sqrt (n : ℝ) ≤ (Erdos724.maxMOLS n : ℝ)

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Odd n → c * Real.sqrt (n : ℝ) ≤ (Erdos724.maxMOLS n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos724.erdos_724 := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  have hsq : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  rcases Nat.even_or_odd n with hev | hodd
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c1 c2) hsq) (hn1 hev)
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c1 c2) hsq) (hn2 hodd)

end OMA.R_Erdos724_erdos_724_R2
