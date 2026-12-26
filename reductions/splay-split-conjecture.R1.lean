import OMAStatements.S_splay_split_conjecture

/-!
# Minimum-First vs. Interior-First Split for the Splay Split Conjecture

Splits the linear-time splay split conjecture according to whether the split sequence begins with
the minimum key `0`:
1. `H1`: Split sequences starting at key `0` (`l.head? = some 0`).
2. `H2`: Split sequences not starting at key `0` (`l.head? ≠ some 0`).
-/

namespace OMA.R_splay_split_conjecture_R1

open OMA.S_splay_split_conjecture

def H1 : Prop :=
  ∃ C : Nat, ∀ (n : Nat) (t : Tree) (l : List Nat),
    t.keys = List.range n → l.Perm (List.range n) → l.head? = some 0 →
    splitAll l [t] ≤ C * n

def H2 : Prop :=
  ∃ C : Nat, ∀ (n : Nat) (t : Tree) (l : List Nat),
    t.keys = List.range n → l.Perm (List.range n) → l.head? ≠ some 0 →
    splitAll l [t] ≤ C * n

theorem main : H1 → H2 → type_of% @OMA.S_splay_split_conjecture.main := by
  intro h1 h2
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 C2, fun n t l ht hl => ?_⟩
  by_cases hhead : l.head? = some 0
  · exact Nat.le_trans (hC1 n t l ht hl hhead) (Nat.mul_le_mul_right n (Nat.le_max_left C1 C2))
  · exact Nat.le_trans (hC2 n t l ht hl hhead) (Nat.mul_le_mul_right n (Nat.le_max_right C1 C2))

end OMA.R_splay_split_conjecture_R1
