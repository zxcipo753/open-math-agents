import FormalConjectures.ErdosProblems.«322»

/-!
# Reduction for Erdős Problem 322

We unconditionally prove that `1 ≤ representationCount k k` for every `k ≥ 1`
(witnessed by the all-ones tuple `1^k + … + 1^k = k`) and split `k ≥ 3` cleanly into:
* `H1`: sums of three cubes (`k = 3`),
* `H2`: sums of `k` `k`-th powers for `k ≥ 4`.
-/

namespace OMA.R_Erdos322_erdos_322_R4

private lemma one_le_repCount_self {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ Erdos322.representationCount k k := by
  unfold Erdos322.representationCount
  apply Finset.card_pos.mpr
  refine ⟨fun _ => ⟨1, by omega⟩, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun _ => by simp, ?_⟩
  simp

def H1 : Prop :=
  ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount 3 n}.Infinite

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount k n}.Infinite

theorem main : H1 → H2 → type_of% @Erdos322.erdos_322 := by
  intro h1 h2 k hk
  have _ := one_le_repCount_self (k := k) (by omega)
  by_cases hk3 : k = 3
  · subst hk3
    exact h1
  · exact h2 k (by omega)

end OMA.R_Erdos322_erdos_322_R4
