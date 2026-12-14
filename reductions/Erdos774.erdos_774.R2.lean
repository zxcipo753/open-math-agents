import FormalConjectures.ErdosProblems.«774»

/-!
# Reduction for Erdős Problem 774

We unconditionally prove that every proportionately dissociated set `A ⊆ ℕ` excludes `0`
(since any nonempty dissociated subset of `{0}` would have `∑ ∅ = ∑ {0} = 0`).
We then split infinite proportionately dissociated sets `A ⊆ ℕ \ {0}` according to
whether `A` contains infinitely many even integers (`H1`) or only finitely many (`H2`).
-/

namespace OMA.R_Erdos774_erdos_774_R2

private lemma zero_notMem_of_propDiss {A : Set ℕ} (hA : A.IsProportionatelyDissociated) :
    0 ∉ A := by
  intro h0
  obtain ⟨c, hc, hprop⟩ := hA
  have hsub : (({0} : Finset ℕ) : Set ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rwa [hx]
  obtain ⟨S, hSsub, hScard, hSdiss⟩ := hprop {0} hsub
  have hSpos : 0 < S.card := by
    have h1 : (0 : ℝ) < (S.card : ℝ) := by
      simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hScard
      linarith
    exact_mod_cast h1
  have hSeq : S = {0} := by
    rcases Finset.subset_singleton_iff.mp hSsub with hEmpty | hSing
    · simp [hEmpty] at hSpos
    · exact hSing
  have hEq : (∅ : Finset ℕ) = ({0} : Finset ℕ) := by
    apply hSdiss
    · simp
    · simp [hSeq]
    · simp
  exact Finset.empty_ne_singleton 0 hEq

def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite → 0 ∉ A → A.IsProportionatelyDissociated →
    (A ∩ { n : ℕ | Even n }).Infinite →
    ∃ T : Set (Set ℕ), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T

def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → 0 ∉ A → A.IsProportionatelyDissociated →
    (A ∩ { n : ℕ | Even n }).Finite →
    ∃ T : Set (Set ℕ), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T

theorem main : H1 → H2 → type_of% @Erdos774.erdos_774 := by
  intro h1 h2 A hinf hprop
  have h0 : 0 ∉ A := zero_notMem_of_propDiss hprop
  by_cases hev : (A ∩ { n : ℕ | Even n }).Infinite
  · exact h1 A hinf h0 hprop hev
  · exact h2 A hinf h0 hprop (Set.not_infinite.mp hev)

end OMA.R_Erdos774_erdos_774_R2
