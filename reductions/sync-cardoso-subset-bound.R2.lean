import OMAStatements.S_sync_cardoso_subset_bound

/-!
# Pair-Merging (`S.card = 2`) vs. Larger-Subset (`3 ≤ S.card`) Split for Cardoso's Subset Bound

Proves the singleton case `S.card = 1` unconditionally (the empty word merges `{q}` and matches
`(n - 1)^2` identically), and splits all remaining subsets (`2 ≤ S.card`) into:
1. `H1`: Pair synchronization (`S.card = 2`).
2. `H2`: Larger subsets (`3 ≤ S.card`).
-/

namespace OMA.R_sync_cardoso_subset_bound_R2

open OMA.S_sync_cardoso_subset_bound

private lemma base_singleton {n k : ℕ} (δ : Aut n k) (S : Finset (Fin n)) (hS : S.card = 1) :
    ∃ w : List (Fin k),
      w.length + ceilDiv (n - 1) 1 * (2 * n - 1 * ceilDiv n 1 - 1) ≤ (n - 1) ^ 2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q := by
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hS
  refine ⟨[], ?_, q, fun p hp => by simp [Finset.mem_singleton.mp hp, act]⟩
  have h1 : ceilDiv (n - 1) 1 = n - 1 := by unfold ceilDiv; omega
  have h2 : ceilDiv n 1 = n := by unfold ceilDiv; omega
  rw [List.length_nil, zero_add, h1, h2, one_mul]
  have h3 : 2 * n - n - 1 = n - 1 := by omega
  rw [h3, sq]

def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    ∀ S : Finset (Fin n), S.card = 2 →
    let s := S.card
    ∃ w : List (Fin k), w.length + ceilDiv (n - s) s * (2 * n - s * ceilDiv n s - 1) ≤ (n - 1) ^ 2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    ∀ S : Finset (Fin n), 3 ≤ S.card →
    let s := S.card
    ∃ w : List (Fin k), w.length + ceilDiv (n - s) s * (2 * n - s * ceilDiv n s - 1) ≤ (n - 1) ^ 2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

theorem main : H1 → H2 → type_of% @OMA.S_sync_cardoso_subset_bound.main := by
  intro h1 h2 n k δ hreset S hne
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  by_cases hc1 : S.card = 1
  · dsimp only
    rw [hc1]
    exact base_singleton δ S hc1
  · by_cases hc2 : S.card = 2
    · exact h1 n k δ hreset S hc2
    · exact h2 n k δ hreset S (by omega)

end OMA.R_sync_cardoso_subset_bound_R2
