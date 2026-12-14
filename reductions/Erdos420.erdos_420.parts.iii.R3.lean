import FormalConjectures.ErdosProblems.«420»

/-!
# Reduction for Erdős Problem 420, Part (iii)

We split the density target `(1, ∞) ⊆ closure (Set.range (F f))` cleanly at `2`:
* `H1`: density in the bounded interval `(1, 2)`,
* `H2`: density in the unbounded ray `[2, ∞)`.
-/

namespace OMA.R_Erdos420_erdos_420_parts_iii_R3

open Filter

def H1 : Prop :=
  ∀ f : ℕ → ℝ, Monotone f → (∀ n, f n ≤ Real.log n) → Tendsto f atTop atTop →
    Set.Ioo (1 : ℝ) 2 ⊆ closure (Set.range (Erdos420.F f))

def H2 : Prop :=
  ∀ f : ℕ → ℝ, Monotone f → (∀ n, f n ≤ Real.log n) → Tendsto f atTop atTop →
    Set.Ici (2 : ℝ) ⊆ closure (Set.range (Erdos420.F f))

theorem main : H1 → H2 → type_of% @Erdos420.erdos_420.parts.iii := by
  intro h1 h2 f hmono hle htend x hx
  rcases lt_or_ge x 2 with hlt | hge
  · exact h1 f hmono hle htend ⟨hx, hlt⟩
  · exact h2 f hmono hle htend hge

end OMA.R_Erdos420_erdos_420_parts_iii_R3
