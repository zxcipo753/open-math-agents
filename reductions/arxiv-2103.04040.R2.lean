import OMAStatements.S_arxiv_2103_04040

/-!
Reduction R1 for `arxiv-2103.04040`.

Splits existence of a `p`-base of size at most `2` for finite groups by prime `p`:
* `H1`: prime `p = 2`;
* `H2`: odd primes `p > 2`.
-/

namespace OMA.R_arxiv_2103_04040_R2

open OMA.S_arxiv_2103_04040

/-- Existence of a `2`-base of size at most `2` in every finite group. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPBase 2 Δ

/-- Existence of a `p`-base of size at most `2` in every finite group for odd primes `p > 2`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → 2 < p →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPBase p Δ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2103_04040.main := by
  intro h1 h2 G _ _ p hp
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hpeq : p = 2
  · subst hpeq
    exact h1 G
  · exact h2 G p hp (by omega)

end OMA.R_arxiv_2103_04040_R2
