import OMAStatements.S_arxiv_2603_08510
import Mathlib

/-!
# Four-Way Separation of Overpartition Congruences (arxiv-2603.08510)

Separates the four conjectured Ramanujan-type congruences for `overpartitionCount` modulo
the primes `7`, `19`, `17`, and `23` into independent arithmetic subproblems.
-/

namespace OMA.R_arxiv_2603_08510_R2

open OMA.S_arxiv_2603_08510

/-- Modulo-7 overpartition congruence. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 3 → jacobiSym n 7 = 1 → 7 ∣ overpartitionCount (2 ^ 4 * n)

/-- Modulo-19 overpartition congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 3 → jacobiSym n 17 = -1 → jacobiSym n 19 = 1 →
    19 ∣ overpartitionCount (17 ^ 2 * 4 * n)

/-- Modulo-17 overpartition congruence. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 8 = 3 → jacobiSym n 11 = -1 →
    17 ∣ overpartitionCount (17 * 11 ^ 2 * n)

/-- Modulo-23 overpartition congruence. -/
def H4 : Prop :=
  ∀ n : ℕ, n % 8 = 5 → jacobiSym n 13 = 1 →
    23 ∣ overpartitionCount (23 * 13 ^ 2 * n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2603_08510.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_arxiv_2603_08510_R2
