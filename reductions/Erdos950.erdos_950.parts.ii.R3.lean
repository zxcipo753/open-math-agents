import FormalConjectures.ErdosProblems.«950»

/-!
# Reduction for Erdős Problem 950, Part (ii)

We unconditionally prove that `atTop.limsup (fun n => (Erdos950.f n : EReal)) = ⊤`
follows from unboundedness `∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M ≤ Erdos950.f n`, and decompose
unboundedness into two stages:
* `H1`: arbitrarily large `n` achieving `2 ≤ Erdos950.f n`,
* `H2`: upgrading `H1` to arbitrarily large thresholds `M ≤ Erdos950.f n`.
-/

namespace OMA.R_Erdos950_erdos_950_parts_ii_R3

open Filter

private lemma limsup_top_of_unbounded
    (hunb : ∀ M : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M ≤ Erdos950.f n) :
    atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) = ⊤ := by
  rw [eq_top_iff]
  by_contra hlt
  have hne : atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) ≠ ⊤ :=
    fun heq => hlt (by simp [heq])
  obtain ⟨M, hM⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne)
  have hfreq : ∃ᶠ n : ℕ in atTop, (M : EReal) ≤ (Erdos950.f n : EReal) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnN, hle⟩ := hunb M N
    exact ⟨n, hnN, EReal.coe_le_coe_iff.mpr hle⟩
  have hle : (M : EReal) ≤ atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) :=
    Filter.le_limsup_of_frequently_le hfreq
  exact not_lt_of_ge hle hM.1

def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (2 : ℝ) ≤ Erdos950.f n

def H2 : Prop :=
  (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (2 : ℝ) ≤ Erdos950.f n) →
  ∀ M : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M ≤ Erdos950.f n

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.ii := by
  intro h1 h2
  exact limsup_top_of_unbounded (h2 h1)

end OMA.R_Erdos950_erdos_950_parts_ii_R3
