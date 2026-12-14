import OMAStatements.S_arxiv_2506_01830
import Mathlib

/-!
# Base Case n = 1 Proof and Parity Split of Orbit Convergence (arxiv-2506.01830)

Unconditionally proves `n = 1` via `k = 0` (`R^[0] 1 = 1`) and splits `n ≥ 2` into
even starting integers `n ≥ 2` and odd starting integers `n ≥ 3`.
-/

namespace OMA.R_arxiv_2506_01830_R4

open OMA.S_arxiv_2506_01830

/-- Orbit convergence to 1 for even `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ k : ℕ, R^[k] n = 1

/-- Orbit convergence to 1 for odd `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∃ k : ℕ, R^[k] n = 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_01830.main := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨0, rfl⟩
  · rcases Nat.even_or_odd n with hev | hodd
    · exact h1 n (by omega) hev
    · exact h2 n (by obtain ⟨r, hr⟩ := hodd; omega) hodd

end OMA.R_arxiv_2506_01830_R4
