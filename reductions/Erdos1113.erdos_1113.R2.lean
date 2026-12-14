import FormalConjectures.ErdosProblems.«1113»
import Mathlib

/-!
# Cardinality-Threshold Decomposition of Prime Covering Obstructions (Erdos1113.erdos_1113)

Reduces the existence of a Sierpinski number with no finite prime covering set to two
parts: existence of a Sierpinski number avoiding all prime covering sets of cardinality at
most `10` (`H1`), and ruling out larger prime covering sets (`card > 10`) for any such
Sierpinski number (`H2`).
-/

namespace OMA.R_Erdos1113_erdos_1113_R2

open Erdos1113

/-- Existence of a Sierpinski number avoiding every prime covering set of size at most `10`. -/
def H1 : Prop :=
  ∃ k : ℕ, k.IsSierpinskiNumber ∧
    ∀ P : Finset ℕ, P.card ≤ 10 → (∀ p ∈ P, p.Prime) →
      ∃ n : ℕ, ∀ p ∈ P, ¬ p ∣ (k * 2 ^ n + 1)

/-- Any such Sierpinski number also avoids every prime covering set of size strictly above `10`. -/
def H2 : Prop :=
  ∀ k : ℕ, k.IsSierpinskiNumber →
    (∀ P : Finset ℕ, P.card ≤ 10 → (∀ p ∈ P, p.Prime) →
      ∃ n : ℕ, ∀ p ∈ P, ¬ p ∣ (k * 2 ^ n + 1)) →
    ∀ P : Finset ℕ, 10 < P.card → (∀ p ∈ P, p.Prime) →
      ∃ n : ℕ, ∀ p ∈ P, ¬ p ∣ (k * 2 ^ n + 1)

theorem main : H1 → H2 → type_of% @Erdos1113.erdos_1113 := by
  intro h1 h2
  rcases h1 with ⟨k, hsierp, hsmall⟩
  refine ⟨k, hsierp, ?_⟩
  rintro ⟨P, hP, hcov⟩
  by_cases hle : P.card ≤ 10
  · rcases hsmall P hle hP with ⟨n, hn⟩
    rcases hcov n with ⟨p, hpP, hdvd⟩
    exact hn p hpP hdvd
  · rcases h2 k hsierp hsmall P (by omega) hP with ⟨n, hn⟩
    rcases hcov n with ⟨p, hpP, hdvd⟩
    exact hn p hpP hdvd

end OMA.R_Erdos1113_erdos_1113_R2
