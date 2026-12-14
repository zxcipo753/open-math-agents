import FormalConjectures.Wikipedia.CramerConjecture

/-!
# Reduce Cramér's `limsup = 1` conjecture to the asymptotic upper bound and an extremal prime subsequence

Proves directly that any strictly increasing subsequence `a : ℕ → ℕ` along which `cramerRatio (a k) → 1`
witnesses `∃ᶠ n, 1 - ε ≤ cramerRatio n` for every `ε > 0` (via `StrictMono.id_le`), reducing
Cramér's limit-superior prediction to the asymptotic upper bound `cramerRatio n ≤ 1 + ε` (`H1`)
and existence of a Cramér-extremal subsequence converging to `1` (`H2`).
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R2

open Filter Topology CramerConjecture

private theorem frequently_of_subseq_tendsto {u : ℕ → ℝ} {a : ℕ → ℕ}
    (hmono : StrictMono a) (htend : Tendsto (fun k => u (a k)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n : ℕ in atTop, 1 - ε ≤ u n := by
  rw [Metric.tendsto_atTop] at htend
  rcases htend ε hε with ⟨K, hK⟩
  rw [Filter.frequently_atTop]
  intro N
  let k := max K N
  refine ⟨a k, le_trans (le_max_right K N) (hmono.id_le k), ?_⟩
  have hdist := hK k (le_max_left K N)
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

/-- Asymptotic Cramér upper bound: for every `ε > 0`, eventually `cramerRatio n ≤ 1 + ε`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, cramerRatio n ≤ 1 + ε

/-- Extremal prime-gap subsequence: there exists a strictly increasing sequence of indices along
which `cramerRatio` converges to `1`. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ, StrictMono a ∧ Tendsto (fun k => cramerRatio (a k)) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture.variants.limsup_eq_one := by
  intro h1 h2
  rcases h2 with ⟨a, hmono, htend⟩
  exact ⟨h1, fun ε hε => frequently_of_subseq_tendsto hmono htend hε⟩

end OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R2
