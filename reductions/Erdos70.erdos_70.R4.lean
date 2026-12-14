import FormalConjectures.ErdosProblems.«70»

/-!
Splits the finite blue-side size `n ≥ 2` across even (`H1`) and odd (`H2`) integers.
-/

namespace OMA.R_Erdos70_erdos_70_R4

open Cardinal Erdos70

/-- Even blue-side sizes `n ≥ 2`. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), β.card ≤ ℵ₀ → 2 ≤ n → Even n →
    RealCardinalRamsey3 β n

/-- Odd blue-side sizes `n ≥ 3`. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), β.card ≤ ℵ₀ → 3 ≤ n → Odd n →
    RealCardinalRamsey3 β n

theorem main : H1 → H2 → type_of% @Erdos70.erdos_70 := by
  intro h1 h2 β n hβ hn
  rcases Nat.even_or_odd n with hev | hodd
  · have ⟨_m_eo, _hm_eo⟩ := hev
    exact h1 β n hβ hn hev
  · have ⟨_m_eo, _hm_eo⟩ := hodd
    exact h2 β n hβ (by omega) hodd

end OMA.R_Erdos70_erdos_70_R4
