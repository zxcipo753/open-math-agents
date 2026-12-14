import OMAReductions.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1

/-!
# Balanced Split (`k < 320000` vs. `320000 < k`) for `wp-is-509-203-the-lowest-riesel-number.R1.H2.R1.H2`

Partitions the 20 remaining even-exponent Riesel candidates in
`OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1.H2` into two balanced 10-element halves:
- `H1`: the 10 candidates below `320000`;
- `H2`: the 10 candidates above `320000`.
-/

namespace OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1_H2_R1

/-- Even-exponent Riesel candidates below `320000`. -/
def H1 : Prop :=
  ∀ k ∈ ({23669, 31859, 74699, 81041, 121889, 161669, 206231, 245561, 315929, 319511} : Finset ℕ),
    ∃ n : ℕ, 20 ≤ n ∧ Even n ∧
      ∃ P : ZMod (k * 2 ^ n - 1), ((fun t : ZMod (k * 2 ^ n - 1) => t ^ 2 - 2)^[n - 2]) P = 0

/-- Even-exponent Riesel candidates above `320000`. -/
def H2 : Prop :=
  ∀ k ∈ ({324011, 327671, 336839, 344759, 362609, 365159, 368411, 384539, 386801, 474491} : Finset ℕ),
    ∃ n : ℕ, 20 ≤ n ∧ Even n ∧
      ∃ P : ZMod (k * 2 ^ n - 1), ((fun t : ZMod (k * 2 ^ n - 1) => t ^ 2 - 2)^[n - 2]) P = 0

theorem main : H1 → H2 → OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1.H2 := by
  intro hlo hhi k hk
  have hpart :
      ({23669, 31859, 74699, 81041, 121889, 161669, 206231, 245561, 315929, 319511, 324011, 327671, 336839, 344759, 362609, 365159, 368411, 384539, 386801, 474491} : Finset ℕ) =
      ({23669, 31859, 74699, 81041, 121889, 161669, 206231, 245561, 315929, 319511} : Finset ℕ) ∪
      ({324011, 327671, 336839, 344759, 362609, 365159, 368411, 384539, 386801, 474491} : Finset ℕ) := by
    decide
  rw [hpart, Finset.mem_union] at hk
  rcases hk with h1 | h2
  · exact hlo k h1
  · exact hhi k h2

end OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1_H2_R1
