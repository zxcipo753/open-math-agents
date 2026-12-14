import OMAStatements.S_wp_o_minimal

/-!
# Boolean-algebra closure, `k = 0` exponential dominance discharge, and Tarski–Seidenberg base vs trans-exponential extension split for o-minimal structures

Reduces `OMA.S_wp_o_minimal.main` by proving unconditionally:
1. Every `IsExpansionOfRealField D` is closed under empty sets (`∅ ∈ D n`) and binary
   intersections (`A ∩ B ∈ D n`), derived from complementation and union.
2. For every `t : ℝ`, `t < Real.exp t`; hence any function `f : ℝ → ℝ` that eventually exceeds
   `Real.exp^[k]` for all `1 ≤ k` automatically exceeds `Real.exp^[0] = id` as well.
3. Splits the existence of a trans-exponential o-minimal expansion of `ℝ` into:
   * `H1`: Existence of a base o-minimal expansion `D₀` of the real ordered field (Tarski–Seidenberg).
   * `H2`: Trans-exponential extension: given any o-minimal expansion `D₀` of `ℝ` (closed under
     `∅` and `∩`), there exists an o-minimal expansion `D` extending `D₀` with a definable function
     `f : ℝ → ℝ` eventually exceeding `Real.exp^[k]` for every `k ≥ 1`.
-/

namespace OMA.R_wp_o_minimal_R1

open Filter OMA.S_wp_o_minimal

private lemma empty_and_inter_mem_of_expansion {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))}
    (hD : IsExpansionOfRealField D) :
    (∀ n, (∅ : Set (Fin n → ℝ)) ∈ D n) ∧
    (∀ n, ∀ A ∈ D n, ∀ B ∈ D n, A ∩ B ∈ D n) := by
  refine ⟨fun n => ?_, fun n A hA B hB => ?_⟩
  · have h := hD.2.1 n Set.univ (hD.1 n)
    simpa [Set.compl_univ] using h
  · have hAc : Aᶜ ∈ D n := hD.2.1 n A hA
    have hBc : Bᶜ ∈ D n := hD.2.1 n B hB
    have hu : Aᶜ ∪ Bᶜ ∈ D n := hD.2.2.1 n Aᶜ hAc Bᶜ hBc
    have hc : (Aᶜ ∪ Bᶜ)ᶜ ∈ D n := hD.2.1 n (Aᶜ ∪ Bᶜ) hu
    simpa [Set.compl_union, compl_compl] using hc

private lemma trans_exp_all_of_ge_one {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, 1 ≤ k → ∀ᶠ t in atTop, Real.exp^[k] t < f t) :
    ∀ k : ℕ, ∀ᶠ t in atTop, Real.exp^[k] t < f t := by
  intro k
  cases k with
  | zero =>
    filter_upwards [hf 1 le_rfl] with t ht
    have hlt : t < Real.exp t := by linarith [Real.add_one_le_exp t]
    simpa using hlt.trans ht
  | succ k =>
    exact hf (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- Base o-minimal expansion of the real ordered field (Tarski–Seidenberg). -/
def H1 : Prop :=
  ∃ D₀ : ∀ n : ℕ, Set (Set (Fin n → ℝ)),
    IsExpansionOfRealField D₀ ∧ IsOMinimal D₀

/-- Trans-exponential extension of a base o-minimal real field expansion: given `D₀` closed under
`∅` and `∩`, there exists an o-minimal expansion `D` extending `D₀` with a definable function `f`
eventually exceeding `Real.exp^[k]` for all `1 ≤ k`. -/
def H2 : Prop :=
  ∀ D₀ : ∀ n : ℕ, Set (Set (Fin n → ℝ)),
    IsExpansionOfRealField D₀ → IsOMinimal D₀ →
    (∀ n, (∅ : Set (Fin n → ℝ)) ∈ D₀ n) →
    (∀ n, ∀ A ∈ D₀ n, ∀ B ∈ D₀ n, A ∩ B ∈ D₀ n) →
    ∃ (D : ∀ n : ℕ, Set (Set (Fin n → ℝ))) (f : ℝ → ℝ),
      (∀ n, D₀ n ⊆ D n) ∧
      IsExpansionOfRealField D ∧ IsOMinimal D ∧
      {x : Fin 2 → ℝ | f (x 0) = x 1} ∈ D 2 ∧
      ∀ k : ℕ, 1 ≤ k → ∀ᶠ t in atTop, Real.exp^[k] t < f t

theorem main : H1 → H2 → type_of% @OMA.S_wp_o_minimal.main := by
  intro h1 h2
  obtain ⟨D₀, hD₀, hom₀⟩ := h1
  obtain ⟨hemp, hinter⟩ := empty_and_inter_mem_of_expansion hD₀
  obtain ⟨D, f, _, hD, hom, hgraph, hgrow⟩ := h2 D₀ hD₀ hom₀ hemp hinter
  exact ⟨D, f, hD, hom, hgraph, trans_exp_all_of_ge_one hgrow⟩

end OMA.R_wp_o_minimal_R1
