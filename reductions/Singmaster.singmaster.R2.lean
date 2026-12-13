import FormalConjectures.Wikipedia.Singmaster

/-!
# Parity Split (`Even t` vs. `Odd t`) for Singmaster's Binomial-Coefficient Multiplicity Conjecture (`R2`)

Splits `Singmaster.singmaster` (`∃ C, ∀ t > 1, ...`) into even targets (`H1`, bound `C₁`) and
odd targets (`H2`, bound `C₂`), recombining via `C = max C₁ C₂`.
-/

namespace OMA.R_Singmaster_singmaster_R2

/-- Uniform multiplicity bound for even integers `t > 1`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, 1 < t → Even t →
    (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard ≤ C

/-- Uniform multiplicity bound for odd integers `t > 1`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ t : ℕ, 1 < t → Odd t →
    (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard ≤ C

theorem main : H1 → H2 → type_of% @Singmaster.singmaster := by
  rintro ⟨C₁, h1⟩ ⟨C₂, h2⟩
  refine ⟨max C₁ C₂, fun t ht => ?_⟩
  rcases Nat.even_or_odd t with hev | hodd
  · obtain ⟨hfin, hcard⟩ := h1 t ht hev
    exact ⟨hfin, hcard.trans (le_max_left _ _)⟩
  · obtain ⟨hfin, hcard⟩ := h2 t ht hodd
    exact ⟨hfin, hcard.trans (le_max_right _ _)⟩

end OMA.R_Singmaster_singmaster_R2
