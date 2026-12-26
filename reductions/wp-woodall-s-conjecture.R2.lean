import OMAStatements.S_wp_woodall_s_conjecture

/-!
# Small-Dicut (`k ≤ 3`) vs. Large-Dicut (`4 ≤ k`) Split for Woodall's Conjecture

Splits Woodall's conjecture on packing dijoins in finite directed graphs by minimum dicut size `k`:
1. `H1`: Small dicut capacity `k ≤ 3`.
2. `H2`: Larger dicut capacity `4 ≤ k`.
-/

namespace OMA.R_wp_woodall_s_conjecture_R2

open OMA.S_wp_woodall_s_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    k ≤ 3 →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
      ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
        ∀ i j, i ≠ j → Disjoint (J i) (J j)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    4 ≤ k →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
      ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
        ∀ i j, i ≠ j → Disjoint (J i) (J j)

theorem main : H1 → H2 → type_of% @OMA.S_wp_woodall_s_conjecture.main := by
  intro h1 h2 V _ _ E k hk
  by_cases hle : k ≤ 3
  · exact h1 V E k hle hk
  · exact h2 V E k (by omega) hk

end OMA.R_wp_woodall_s_conjecture_R2
