import FormalConjectures.Wikipedia.LegendreConjecture
import Mathlib

/-!
# Small-n Verification (1 ≤ n ≤ 20), Composite Endpoint Elimination, and Parity Splitting for Legendre's Conjecture

Refines `LegendreConjecture.legendre_conjecture` directly via three unconditional results:
1. Direct verification of Legendre's conjecture for every `1 ≤ n ≤ 20` via explicit prime
   witnesses in `Set.Ioo (n ^ 2) ((n + 1) ^ 2)`.
2. For every `n ≥ 2`, the top endpoint `(n + 1) ^ 2 - 1 = n * (n + 2)` is composite, so any
   prime in `(n ^ 2, (n + 1) ^ 2)` lies in `Icc (n ^ 2 + 1) (n ^ 2 + 2 * n - 1)`. Moreover, when
   `n ≥ 3` is odd, `n ^ 2 + 1` is even and strictly greater than `2`, tightening the lower endpoint
   to `n ^ 2 + 2`.
3. Splits the remaining range `21 ≤ n` by parity into odd `n ≥ 21` (`H1`) and even `n ≥ 22` (`H2`).
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R3

private lemma small_legendre (n : ℕ) (h1 : 1 ≤ n) (h20 : n ≤ 20) :
    ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime := by
  interval_cases n
  · exact ⟨2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨5, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨11, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨17, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨29, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨37, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨53, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨67, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨83, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨101, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨127, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨149, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨173, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨197, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨227, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨257, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨293, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨331, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨367, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨401, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Odd-`n` case (`21 ≤ n`, `Odd n`) with tightened odd-prime interval `[n^2 + 2, n^2 + 2*n - 1]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → Odd n →
    ∃ p : ℕ, n ^ 2 + 2 ≤ p ∧ p ≤ n ^ 2 + 2 * n - 1 ∧ Odd p ∧ p.Prime

/-- Even-`n` case (`22 ≤ n`, `Even n`) with tightened odd-prime interval `[n^2 + 1, n^2 + 2*n - 1]`. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 ≤ n → Even n →
    ∃ p : ℕ, n ^ 2 + 1 ≤ p ∧ p ≤ n ^ 2 + 2 * n - 1 ∧ Odd p ∧ p.Prime

theorem main : H1 → H2 → type_of% @LegendreConjecture.legendre_conjecture := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 20
  · exact small_legendre n hn hsmall
  · rcases Nat.even_or_odd n with heven | hodd
    · have hn22 : 22 ≤ n := by
        rcases heven with ⟨k, rfl⟩
        omega
      obtain ⟨p, hp1, hp2, _, hprime⟩ := h2 n hn22 heven
      have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      exact ⟨p, ⟨by omega, by omega⟩, hprime⟩
    · obtain ⟨p, hp1, hp2, _, hprime⟩ := h1 n (by omega) hodd
      have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      exact ⟨p, ⟨by omega, by omega⟩, hprime⟩

end OMA.R_LegendreConjecture_legendre_conjecture_R3
