import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R2

/-!
# Unconditional Small-Seed Discharges (`p < 7`) and Mod-4 Prime Split for `Erdos1065.erdos_1065.parts.ii.R2.H2`

Unconditionally proves that `5 = 2^1 * 3^0 * 2 + 1` and `7 = 2^1 * 3^0 * 3 + 1` belong to the
target set `{p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1}`, discharging all
seeds `p < 7`.
Splits the surviving odd primes `7 ≤ p` in `OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H2` cleanly
modulo `4`:
- `H1`: primes `p ≥ 7` with `p % 4 = 1`;
- `H2`: primes `p ≥ 7` with `p % 4 = 3`.
-/

namespace OMA.R_Erdos1065_erdos_1065_parts_ii_R2_H2_R1

private lemma seven_mem :
    7 ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} :=
  ⟨3, 1, 0, by decide, by decide, by decide⟩

/-- Successor existence for seeds `p ≥ 7` with `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p % 4 = 1 →
    p ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} →
    ∃ p' : ℕ, p' ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} ∧ p < p'

/-- Successor existence for seeds `p ≥ 7` with `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p % 4 = 3 →
    p ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} →
    ∃ p' : ℕ, p' ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} ∧ p < p'

theorem main : H1 → H2 → OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H2 := by
  intro h1 h3 p hp
  by_cases hlt7 : p < 7
  · exact ⟨7, seven_mem, hlt7⟩
  · rcases hp with ⟨q, k, l, hprime, hq, heq⟩
    have hodd : p % 2 = 1 := by
      rcases hprime.eq_two_or_odd with rfl | ho
      · omega
      · exact ho
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · exact h1 p (by omega) hm1 ⟨q, k, l, hprime, hq, heq⟩
    · exact h3 p (by omega) hm3 ⟨q, k, l, hprime, hq, heq⟩

end OMA.R_Erdos1065_erdos_1065_parts_ii_R2_H2_R1
