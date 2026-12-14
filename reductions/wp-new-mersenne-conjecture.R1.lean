import OMAStatements.S_wp_new_mersenne_conjecture

/-!
# Unconditional `p ∈ {1, 3, 5}` Discharges and Forward vs. Converse Split for `wp-new-mersenne-conjecture`

Unconditionally proves all three implications of the New Mersenne Conjecture for `p = 1` (vacuous,
since `2 ^ 1 - 1 = 1` and `(2 ^ 1 + 1) / 3 = 1` are not prime), `p = 3` (`3 = 2 ^ 1 + 1`, `7`, `3`),
and `p = 5` (`5 = 2 ^ 2 + 1`, `31`, `11`).
Splits the remaining odd integers `7 ≤ p` cleanly into:
- `H1`: the two forward implications (Mersenne-like form plus either primality forces the other);
- `H2`: the converse implication (simultaneous Mersenne and Wagstaff primality forces
  `OfMersenneLikeForm p`).
-/

namespace OMA.R_wp_new_mersenne_conjecture_R1

open OMA.S_wp_new_mersenne_conjecture

/-- Forward implications for odd `p ≥ 7`: `OfMersenneLikeForm p` together with either
`MersennePrimality p` or `FermatQuotientPrimality p` implies the other. -/
def H1 : Prop :=
  ∀ p : ℕ, 7 ≤ p → Odd p →
    (OfMersenneLikeForm p ∧ MersennePrimality p → FermatQuotientPrimality p) ∧
    (OfMersenneLikeForm p ∧ FermatQuotientPrimality p → MersennePrimality p)

/-- Converse implication for odd `p ≥ 7`: simultaneous Mersenne and Wagstaff primality forces
`OfMersenneLikeForm p`. -/
def H2 : Prop :=
  ∀ p : ℕ, 7 ≤ p → Odd p →
    MersennePrimality p ∧ FermatQuotientPrimality p → OfMersenneLikeForm p

theorem main : H1 → H2 → type_of% @OMA.S_wp_new_mersenne_conjecture.main := by
  intro hfwd hconv p hodd
  by_cases hp1 : p = 1
  · subst hp1
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, hm⟩; exact absurd hm (by unfold MersennePrimality; decide)
    · rintro ⟨_, hf⟩; exact absurd hf (by unfold FermatQuotientPrimality; decide)
    · rintro ⟨hm, _⟩; exact absurd hm (by unfold MersennePrimality; decide)
  · by_cases hp3 : p = 3
    · subst hp3
      refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ⟨1, Or.inl (by decide)⟩⟩
      · have h3 : (2 ^ 3 + 1) / 3 = 3 := by decide
        unfold FermatQuotientPrimality; rw [h3]; decide
      · have h7 : 2 ^ 3 - 1 = 7 := by decide
        unfold MersennePrimality; rw [h7]; decide
    · by_cases hp5 : p = 5
      · subst hp5
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ⟨2, Or.inl (by decide)⟩⟩
        · have h11 : (2 ^ 5 + 1) / 3 = 11 := by decide
          unfold FermatQuotientPrimality; rw [h11]; decide
        · have h31 : 2 ^ 5 - 1 = 31 := by decide
          unfold MersennePrimality; rw [h31]; decide
      · have hp7 : 7 ≤ p := by
          rcases hodd with ⟨k, rfl⟩
          omega
        obtain ⟨h1a, h1b⟩ := hfwd p hp7 hodd
        exact ⟨h1a, h1b, hconv p hp7 hodd⟩

end OMA.R_wp_new_mersenne_conjecture_R1
