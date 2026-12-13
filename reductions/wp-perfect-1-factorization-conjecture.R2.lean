import OMAStatements.S_wp_perfect_1_factorization_conjecture

/-!
# Small-Order Discharges (`n = 0, 1`) and Kotzig Prime vs. Composite `2n - 1` Split for Perfect 1-Factorizations (`R2`)

Unconditionally proves `HasPerfectOneFactorization (completeGraph (Fin (2 * n)))` for `n = 0` and
`n = 1`, and splits `2 ≤ n` into Kotzig's prime regime `Nat.Prime (2 * n - 1)` (`H1`) and the
composite regime `¬ Nat.Prime (2 * n - 1)` (`H2`).
-/

open SimpleGraph OMA.S_wp_perfect_1_factorization_conjecture

namespace OMA.R_wp_perfect_1_factorization_conjecture_R2

private lemma p1f_zero : HasPerfectOneFactorization (completeGraph (Fin (2 * 0))) := by
  refine ⟨PEmpty, PEmpty.elim, fun i => PEmpty.elim i, fun i => PEmpty.elim i, ?_,
    fun i => PEmpty.elim i⟩
  intro e he
  induction e using Sym2.ind with
  | _ a b => exact Fin.elim0 a

private lemma p1f_one : HasPerfectOneFactorization (completeGraph (Fin (2 * 1))) := by
  refine ⟨Unit, fun _ => ⊤, ?_, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun e he => ⟨(), by simpa using he⟩, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  intro _
  refine ⟨?_, fun v => trivial⟩
  intro v _
  fin_cases v
  · refine ⟨1, ?_, fun w hw => ?_⟩
    · simp
    · fin_cases w
      · simp at hw
      · rfl
  · refine ⟨0, ?_, fun w hw => ?_⟩
    · simp
    · fin_cases w
      · rfl
      · simp at hw

/-- Kotzig prime regime (`2 ≤ n`, `Nat.Prime (2 * n - 1)`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Nat.Prime (2 * n - 1) →
    HasPerfectOneFactorization (completeGraph (Fin (2 * n)))

/-- Composite `2 * n - 1` regime (`2 ≤ n`, `¬ Nat.Prime (2 * n - 1)`). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime (2 * n - 1) →
    HasPerfectOneFactorization (completeGraph (Fin (2 * n)))

theorem main : H1 → H2 → type_of% @OMA.S_wp_perfect_1_factorization_conjecture.main := by
  intro h1 h2 n
  by_cases h0 : n = 0
  · subst h0; exact p1f_zero
  · by_cases h1n : n = 1
    · subst h1n; exact p1f_one
    · by_cases hp : Nat.Prime (2 * n - 1)
      · exact h1 n (by omega) hp
      · exact h2 n (by omega) hp

end OMA.R_wp_perfect_1_factorization_conjecture_R2
