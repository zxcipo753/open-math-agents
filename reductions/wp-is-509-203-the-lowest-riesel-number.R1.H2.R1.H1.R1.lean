import OMAReductions.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1

/-!
# Balanced Split (`k < 300000` vs. `300000 < k`) for `wp-is-509-203-the-lowest-riesel-number.R1.H2.R1.H1`

Partitions the 21 remaining odd-exponent Riesel candidates in
`OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1.H1` into two balanced subfamilies:
- `H1`: the 9 candidates below `300000`;
- `H2`: the 12 candidates above `300000`.
-/

namespace OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1_H1_R1

/-- Odd-exponent Riesel candidates below `300000`. -/
def H1 : Prop :=
  ∀ k ∈ ({38473, 46663, 67117, 129007, 143047, 215443, 226153, 234343, 250027} : Finset ℕ),
    ∃ n : ℕ, 20 ≤ n ∧ Odd n ∧
      ∃ P : ZMod (k * 2 ^ n - 1), ((fun t : ZMod (k * 2 ^ n - 1) => t ^ 2 - 2)^[n - 2]) P = 0

/-- Odd-exponent Riesel candidates above `300000`. -/
def H2 : Prop :=
  ∀ k ∈ ({325123, 342847, 363343, 364903, 371893, 397027, 409753, 444637, 470173, 477583, 485557, 494743} : Finset ℕ),
    ∃ n : ℕ, 20 ≤ n ∧ Odd n ∧
      ∃ P : ZMod (k * 2 ^ n - 1), ((fun t : ZMod (k * 2 ^ n - 1) => t ^ 2 - 2)^[n - 2]) P = 0

theorem main : H1 → H2 → OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1.H1 := by
  intro hlo hhi k hk
  have hpart :
      ({38473, 46663, 67117, 129007, 143047, 215443, 226153, 234343, 250027, 325123, 342847, 363343, 364903, 371893, 397027, 409753, 444637, 470173, 477583, 485557, 494743} : Finset ℕ) =
      ({38473, 46663, 67117, 129007, 143047, 215443, 226153, 234343, 250027} : Finset ℕ) ∪
      ({325123, 342847, 363343, 364903, 371893, 397027, 409753, 444637, 470173, 477583, 485557, 494743} : Finset ℕ) := by
    decide
  rw [hpart, Finset.mem_union] at hk
  rcases hk with h1 | h2
  · exact hlo k h1
  · exact hhi k h2

end OMA.R_wp_is_509_203_the_lowest_riesel_number_R1_H2_R1_H1_R1
