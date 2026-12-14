import FormalConjectures.ErdosProblems.«517»

/-!
# Reduction for Erdős Problem 517

We split Fabry-gap entire power series cleanly along the classical Biernacki (1928)
Fejér-gap boundary:
* `H1`: series with Fejér gaps `∑ 1 / n_k < ∞` (Biernacki's theorem),
* `H2`: genuinely Fabry-not-Fejér gap sequences (`HasFabryGaps n ∧ ¬ HasFejerGaps n`).
-/

namespace OMA.R_Erdos517_erdos_517_R6

def H1 : Prop :=
  ∀ {f : ℂ → ℂ} {n : ℕ → ℕ}, HasFabryGaps n → HasFejerGaps n →
    ∀ {a : ℕ → ℂ}, (∀ k, a k ≠ 0) → (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ∀ z : ℂ, {x : ℂ | f x = z}.Infinite

def H2 : Prop :=
  ∀ {f : ℂ → ℂ} {n : ℕ → ℕ}, HasFabryGaps n → ¬ HasFejerGaps n →
    ∀ {a : ℕ → ℂ}, (∀ k, a k ≠ 0) → (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ∀ z : ℂ, {x : ℂ | f x = z}.Infinite

theorem main : H1 → H2 → type_of% @Erdos517.erdos_517 := by
  intro h1 h2 f n hn a ha hf z
  by_cases hfej : HasFejerGaps n
  · exact h1 hn hfej ha hf z
  · exact h2 hn hfej ha hf z

end OMA.R_Erdos517_erdos_517_R6
