import FormalConjectures.ErdosProblems.«849»

/-!
# Base Case t = 1 Proof and Parity Split of Erdos Problem 849

Unconditionally proves the `t = 1` case using `a = 2` (since `n.choose k = 2` with `1 ≤ k`
and `2 * k ≤ n` holds uniquely for `n = 2, k = 1`), and splits `t ≥ 2` into even and odd `t`.
-/

namespace OMA.R_Erdos849_erdos_849_R2

open Nat

/-- Even multiplicities `t ≥ 2`. -/
def H1 : Prop :=
  ∀ t ≥ 2, Even t → ∃ a : ℕ,
    {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t

/-- Odd multiplicities `t ≥ 3`. -/
def H2 : Prop :=
  ∀ t ≥ 3, Odd t → ∃ a : ℕ,
    {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t

private lemma choose_eq_two_set :
    {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 2} = {2} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk1, h2k, hch⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [Nat.choose_one_right] at hch
      exact hch
    · exfalso
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have h1 : (n' + 2).choose (k' + 2) = (n' + 1).choose (k' + 1) + (n' + 1).choose (k' + 2) :=
        Nat.choose_succ_succ (n' + 1) (k' + 1)
      have h2 : (n' + 1).choose (k' + 1) = n'.choose k' + n'.choose (k' + 1) :=
        Nat.choose_succ_succ n' k'
      have hp1 : 0 < n'.choose k' := Nat.choose_pos (by omega)
      have hp2 : 0 < n'.choose (k' + 1) := Nat.choose_pos (by omega)
      have hp3 : 0 < (n' + 1).choose (k' + 2) := Nat.choose_pos (by omega)
      omega
  · rintro rfl
    exact ⟨1, le_rfl, by decide, by decide⟩

theorem main : H1 → H2 → type_of% @Erdos849.erdos_849 := by
  intro h1 h2 t ht
  by_cases ht1 : t = 1
  · subst ht1
    refine ⟨2, ?_⟩
    rw [choose_eq_two_set, Set.ncard_singleton]
  · rcases Nat.even_or_odd t with hev | hodd
    · exact h1 t (by omega) hev
    · exact h2 t (by obtain ⟨r, hr⟩ := hodd; omega) hodd

end OMA.R_Erdos849_erdos_849_R2
