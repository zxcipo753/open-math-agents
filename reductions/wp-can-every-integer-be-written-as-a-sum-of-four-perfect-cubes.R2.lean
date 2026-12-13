import OMAStatements.S_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes

/-!
# Reduction `wp-can-every-integer-be-written-as-a-sum-of-four-perfect-cubes.R2`

Reduces the sum of four perfect cubes problem (`∀ n : ℤ, ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3`):
1. Proves negation symmetry (`-n = (-a)^3 + (-b)^3 + (-c)^3 + (-d)^3`), reducing to `0 ≤ n`.
2. Discharges all multiples of `6` (`n % 6 = 0`) unconditionally via the polynomial identity
   `6 * k = (k + 1)^3 + (k - 1)^3 + (-k)^3 + (-k)^3`.
3. Discharges all small integers `0 ≤ n ≤ 10` directly with explicit witnesses.
4. Splits the remaining positive integers `n ≥ 11` with `n % 6 ≠ 0` at Demjanenko's classical
   modulo-9 frontier:
   - `H1`: `n % 9 ≠ 4 ∧ n % 9 ≠ 5` (Demjanenko's seven resolved residue classes mod 9), and
   - `H2`: `n % 9 = 4 ∨ n % 9 = 5` (the open `±4 (mod 9)` core).
-/

namespace OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R2

private lemma four_cubes_neg {n : ℤ} (h : ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) :
    ∃ a b c d : ℤ, -n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  rcases h with ⟨a, b, c, d, rfl⟩
  exact ⟨-a, -b, -c, -d, by ring⟩

private lemma four_cubes_mul_six (k : ℤ) :
    ∃ a b c d : ℤ, 6 * k = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 :=
  ⟨k + 1, k - 1, -k, -k, by ring⟩

private lemma four_cubes_small_nonneg {n : ℤ} (h0 : 0 ≤ n) (h10 : n ≤ 10) :
    ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 0, 0, by norm_num⟩
  · exact ⟨1, 1, 0, 0, by norm_num⟩
  · exact ⟨1, 1, 1, 0, by norm_num⟩
  · exact ⟨1, 1, 1, 1, by norm_num⟩
  · exact ⟨2, -1, -1, -1, by norm_num⟩
  · exact ⟨2, -1, -1, 0, by norm_num⟩
  · exact ⟨2, -1, 0, 0, by norm_num⟩
  · exact ⟨2, 0, 0, 0, by norm_num⟩
  · exact ⟨2, 1, 0, 0, by norm_num⟩
  · exact ⟨2, 1, 1, 0, by norm_num⟩

/-- Demjanenko's seven residue classes modulo `9` (`n % 9 ≠ 4`, `n % 9 ≠ 5`) for `n ≥ 11`
not divisible by `6`. -/
def H1 : Prop :=
  ∀ n : ℤ, 11 ≤ n → n % 6 ≠ 0 → n % 9 ≠ 4 → n % 9 ≠ 5 →
    ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3

/-- The open `n ≡ ±4 (mod 9)` core for `n ≥ 11` not divisible by `6`. -/
def H2 : Prop :=
  ∀ n : ℤ, 11 ≤ n → n % 6 ≠ 0 → (n % 9 = 4 ∨ n % 9 = 5) →
    ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes.main := by
  intro hdem hopen
  have hnonneg : ∀ n : ℤ, 0 ≤ n → ∃ a b c d : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 := by
    intro n hn0
    by_cases h6 : n % 6 = 0
    · have hk : n = 6 * (n / 6) := by omega
      rw [hk]
      exact four_cubes_mul_six (n / 6)
    · by_cases h10 : n ≤ 10
      · exact four_cubes_small_nonneg hn0 h10
      · have h11 : 11 ≤ n := by omega
        by_cases h45 : n % 9 = 4 ∨ n % 9 = 5
        · exact hopen n h11 h6 h45
        · exact hdem n h11 h6 (fun h => h45 (Or.inl h)) (fun h => h45 (Or.inr h))
  intro n
  by_cases hn0 : 0 ≤ n
  · exact hnonneg n hn0
  · have hneg := hnonneg (-n) (by omega)
    simpa only [neg_neg] using four_cubes_neg hneg

end OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R2
