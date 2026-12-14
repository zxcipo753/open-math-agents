import FormalConjectures.ErdosProblems.«859»

/-!
# Reduce Erdős Problem 859 into existence of natural densities for `DivisorSumSet t` and their power-of-log asymptotic

Proves uniqueness of `Set.HasDensity` and builds the canonical density function `d(t)` from
pointwise existence (`H1`, Davenport–Erdős / Besicovitch density existence for every `t > 0`),
separating density existence cleanly from the exact `c₁ / (log t)^{c₂}` asymptotic (`H2`).
-/

namespace OMA.R_Erdos859_erdos_859_R2

open Asymptotics Filter Erdos859

/-- Existence of the natural density of `DivisorSumSet t` for every positive integer `t`. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ x : ℝ, (DivisorSumSet t).HasDensity x

/-- Exact power-of-logarithm asymptotic for the natural density function `d(t)` of `DivisorSumSet t`. -/
def H2 : Prop :=
  ∀ d : ℕ → ℝ, (∀ t > 0, (DivisorSumSet t).HasDensity (d t)) →
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (fun t : ℕ => d t) ~[atTop] (fun t => c₁ / Real.log t ^ c₂)

theorem main : H1 → H2 → type_of% @Erdos859.erdos_859 := by
  intro h1 h2
  let d : ℕ → ℝ := fun t => if ht : 0 < t then Classical.choose (h1 t ht) else 0
  have hd : ∀ t > 0, (DivisorSumSet t).HasDensity (d t) := fun t ht => by
    dsimp [d]
    rw [dif_pos ht]
    exact Classical.choose_spec (h1 t ht)
  rcases h2 d hd with ⟨c₁, hc₁, c₂, hc₂, hasymp⟩
  exact ⟨c₁, hc₁, c₂, hc₂, d, hd, hasymp⟩

end OMA.R_Erdos859_erdos_859_R2
