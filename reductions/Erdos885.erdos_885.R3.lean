import FormalConjectures.ErdosProblems.«885»

/-!
# Base Case k = 1 Proof and Split of Erdos Problem 885

Unconditionally proves `k = 1` via `Ns = {1}` (showing `factorDifferenceSet 1 = {0}` has
cardinality 1), and splits `k ≥ 2` into the Erdos-Rosenfeld case `k = 2` and `k ≥ 3`.
-/

namespace OMA.R_Erdos885_erdos_885_R3

open Nat Set Finset Erdos885

/-- The Erdos-Rosenfeld case `k = 2`. -/
def H1 : Prop :=
  ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = 2 ∧
    (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 2

/-- Higher sizes `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k ≥ 3, ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
    (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k

private lemma factorDifferenceSet_one : factorDifferenceSet 1 = {0} := by
  ext d
  simp only [factorDifferenceSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, hab, hd⟩
    have ha : a = 1 := Nat.eq_one_of_mul_eq_one_right hab.symm
    have hb : b = 1 := Nat.eq_one_of_mul_eq_one_left hab.symm
    subst ha; subst hb
    norm_num at hd
    omega
  · rintro rfl
    exact ⟨1, 1, by decide, by norm_num⟩

theorem main : H1 → H2 → type_of% @Erdos885.erdos_885 := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨{1}, by simp, by simp, ?_⟩
    have hinter : (⋂ n ∈ ({1} : Finset ℕ), factorDifferenceSet n) = {0} := by
      simp [factorDifferenceSet_one]
    rw [hinter, Set.ncard_singleton]
  · by_cases hk2 : k = 2
    · subst hk2
      exact h1
    · exact h2 k (by omega)

end OMA.R_Erdos885_erdos_885_R3
