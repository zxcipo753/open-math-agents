import FormalConjectures.Other.BeaverMathOlympiad

/-!
# Reduction for Beaver Math Olympiad Problem 2 (Antihydra)

We unconditionally prove `8 ≤ a n` and strict monotonicity of `a`, and explicitly
compute and discharge the first six states `n = 0, 1, 2, 3, 4, 5` (`b 0 = 0, b 1 = 2,
b 2 = 4, b 3 = 6, b 4 = 5, b 5 = 7`). The remaining regime `n ≥ 6` is split by parity
into even (`H1`) and odd (`H2`) step counts.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2

private lemma a_ge_eight {a : ℕ → ℕ} (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2) : ∀ n, 8 ≤ a n := by
  intro n
  induction n with
  | zero => omega
  | succ k ih =>
    have := a_rec k
    omega

private lemma a_strictMono {a : ℕ → ℕ} (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h8 := a_ge_eight a_ini a_rec n
  have hrec := a_rec n
  omega

private lemma b_small_nonneg {a : ℕ → ℕ} {b : ℕ → ℤ}
    (a_ini : a 0 = 8) (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0) (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1)
    {n : ℕ} (hn : n < 6) : b n ≥ 0 := by
  have ha1 : a 1 = 12 := by rw [a_rec 0, a_ini]
  have ha2 : a 2 = 18 := by rw [a_rec 1, ha1]
  have ha3 : a 3 = 27 := by rw [a_rec 2, ha2]
  have ha4 : a 4 = 40 := by rw [a_rec 3, ha3]
  have hb1 : b 1 = 2 := by rw [b_rec 0, a_ini, b_ini]; norm_num
  have hb2 : b 2 = 4 := by rw [b_rec 1, ha1, hb1]; norm_num
  have hb3 : b 3 = 6 := by rw [b_rec 2, ha2, hb2]; norm_num
  have hb4 : b 4 = 5 := by rw [b_rec 3, ha3, hb3]; norm_num
  have hb5 : b 5 = 7 := by rw [b_rec 4, ha4, hb4]; norm_num
  interval_cases n <;> omega

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (b : ℕ → ℤ),
    a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
    b 0 = 0 → (∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) →
    ∀ n : ℕ, 6 ≤ n → Even n → b n ≥ 0

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (b : ℕ → ℤ),
    a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
    b 0 = 0 → (∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) →
    ∀ n : ℕ, 6 ≤ n → Odd n → b n ≥ 0

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra := by
  intro h1 h2 a b a_ini a_rec b_ini b_rec n
  have _ := a_strictMono a_ini a_rec
  by_cases hn : n < 6
  · exact b_small_nonneg a_ini a_rec b_ini b_rec hn
  · have hn6 : 6 ≤ n := by omega
    rcases Nat.even_or_odd n with hev | hodd
    · exact h1 a b a_ini a_rec b_ini b_rec n hn6 hev
    · exact h2 a b a_ini a_rec b_ini b_rec n hn6 hodd

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2
