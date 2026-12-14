import OMAStatements.S_mo_106746

/-!
# Reduce mo-106746 by splitting the exact J(5,2) genus and the three general Johnson-graph bounds

Decomposes the four-part conjunction into the exact orientable genus of the Johnson graph
`J(5, 2)` (`H1`), the degenerate `t = 0` genus evaluation (`H2`), the Euler-characteristic
lower bound (`H3`), and the clique-decomposition upper bound (`H4`).
-/

namespace OMA.R_mo_106746_R2

open OMA.S_mo_106746

/-- Exact orientable genus of `J(5, 2)`. -/
def H1 : Prop :=
  genus 5 2 = 2

/-- Degenerate case `min k (n - k) = 0` has orientable genus `0`. -/
def H2 : Prop :=
  ∀ n k : ℕ, k ≤ n → min k (n - k) = 0 → genus n k = 0

/-- Euler-characteristic lower bound on the orientable genus of `J(n, k)` for `n ≥ 3` and `t > 0`. -/
def H3 : Prop :=
  ∀ n k : ℕ, k ≤ n →
    let t := min k (n - k)
    let v := n.choose t
    3 ≤ n → 0 < t → 12 + v * t * (n - t) ≤ 12 * genus n k + 6 * v

/-- Clique-decomposition upper bound on the orientable genus of `J(n, k)` for `t > 0`. -/
def H4 : Prop :=
  ∀ n k : ℕ, k ≤ n →
    let t := min k (n - k)
    let v := n.choose t
    let b := n.choose (t - 1)
    0 < t → genus n k + b ≤ b * completeGenus (n - t + 1) + (t - 1) * v + 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_106746.main := by
  intro h1 h2 h3 h4
  refine ⟨h1, fun n k hk => ?_⟩
  exact ⟨h2 n k hk, h3 n k hk, h4 n k hk⟩

end OMA.R_mo_106746_R2
