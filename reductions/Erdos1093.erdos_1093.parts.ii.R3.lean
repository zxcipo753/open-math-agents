import FormalConjectures.ErdosProblems.«1093»

/-!
# Deficiency-2 vs Higher-Deficiency Split of Erdos Problem 1093 (Part ii)

Splits finiteness of binomial coefficients with all prime factors exceeding `k` and
deficiency strictly above 1 into exact deficiency `2` and deficiency `≥ 3`, combining via
`Set.Finite.union`.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R3

open Nat Erdos1093

/-- Exact deficiency 2 (`deficiency n k = 2`). -/
def H1 : Prop :=
  {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k = 2 ∧
    ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Finite

/-- Higher deficiency (`3 ≤ deficiency n k`). -/
def H2 : Prop :=
  {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ 3 ≤ deficiency n k ∧
    ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Finite

theorem main : H1 → H2 → type_of% @Erdos1093.erdos_1093.parts.ii := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro ⟨k, n⟩ ⟨h2k, hdef, hp⟩
  dsimp only at h2k hdef hp ⊢
  by_cases hd2 : deficiency n k = 2
  · left
    exact ⟨h2k, hd2, hp⟩
  · right
    exact ⟨h2k, by change 3 ≤ deficiency n k; omega, hp⟩

end OMA.R_Erdos1093_erdos_1093_parts_ii_R3
